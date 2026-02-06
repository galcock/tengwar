from setuptools import setup, find_packages

setup(
    name="tengwar-lang",
    version="0.3.1",
    description="TENGWAR — The AI-Native Programming Language",
    long_description=open("README.md").read(),
    long_description_content_type="text/markdown",
    author="TENGWAR Project",
    url="https://github.com/tengwarlang/tengwar",
    packages=find_packages(),
    python_requires=">=3.10",
    entry_points={
        "console_scripts": [
            "tengwar=main:main",
        ],
    },
    classifiers=[
        "Programming Language :: Python :: 3",
        "License :: OSI Approved :: MIT License",
        "Topic :: Software Development :: Compilers",
        "Topic :: Software Development :: Interpreters",
    ],
)
