import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223875 : CertTree := (.conflictDup 0 6 6 10)
theorem t223875_ok : checkTreeNode 11 72 15 [2,1,14,8,4,5,10,11,7,6] [] [] t223875 = true := by
  decide +kernel
def t223874 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223874_ok : checkTreeNode 11 72 15 [2,1,0,8,4,5,10,11,7,6] [14] [] t223874 = true := by
  decide +kernel
def t215340 : CertTree := (.branch false t223874 [(2,t223875)])
theorem t215340_ok : checkTreeNode 11 72 14 [2,1,0,8,4,5,10,11,7,6] [] [] t215340 = true := by
  dsimp only [t215340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223874_ok,t223875_ok]
  decide +kernel
def t215339 : CertTree := (.conflictDup 1 3 8 10)
theorem t215339_ok : checkTreeNode 11 72 14 [2,1,13,11,4,5,7,10,8,6] [] [] t215339 = true := by
  decide +kernel
def t215338 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215338_ok : checkTreeNode 11 72 14 [2,1,0,11,4,5,7,10,8,6] [13] [] t215338 = true := by
  decide +kernel
def t215337 : CertTree := (.conflictDup 1 3 8 10)
theorem t215337_ok : checkTreeNode 11 72 14 [2,1,13,7,4,5,12,10,8,6] [] [] t215337 = true := by
  decide +kernel
def t215336 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215336_ok : checkTreeNode 11 72 14 [2,1,0,7,4,5,12,10,8,6] [13] [] t215336 = true := by
  decide +kernel
def t197835 : CertTree := (.advance 8 10 t215340)
theorem t197835_ok : checkTreeNode 11 72 13 [2,1,0,8,4,5,10,11,7,6] [] [] t197835 = true := by
  dsimp only [t197835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215340_ok]
  decide +kernel
def t197834 : CertTree := (.conflictDup 4 7 7 10)
theorem t197834_ok : checkTreeNode 11 72 13 [2,1,10,0,4,5,12,7,8,6] [] [] t197834 = true := by
  decide +kernel
def t197833 : CertTree := (.conflictDup 3 6 7 10)
theorem t197833_ok : checkTreeNode 11 72 13 [2,1,10,12,4,5,0,7,8,6] [] [] t197833 = true := by
  decide +kernel
def t197832 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197832_ok : checkTreeNode 11 72 13 [2,1,10,0,4,5,0,7,8,6] [12] [] t197832 = true := by
  decide +kernel
def t197831 : CertTree := (.branch false t215338 [(2,t215339)])
theorem t197831_ok : checkTreeNode 11 72 13 [2,1,0,11,4,5,7,10,8,6] [] [] t197831 = true := by
  dsimp only [t197831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215338_ok,t215339_ok]
  decide +kernel
def t197830 : CertTree := (.branch false t215336 [(2,t215337)])
theorem t197830_ok : checkTreeNode 11 72 13 [2,1,0,7,4,5,12,10,8,6] [] [] t197830 = true := by
  dsimp only [t197830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215336_ok,t215337_ok]
  decide +kernel
def t197829 : CertTree := (.conflictDup 1 5 7 10)
theorem t197829_ok : checkTreeNode 11 72 13 [2,1,12,7,4,5,0,10,8,6] [] [] t197829 = true := by
  decide +kernel
def t197828 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t197828_ok : checkTreeNode 11 72 13 [2,1,0,7,4,5,0,10,8,6] [12] [] t197828 = true := by
  decide +kernel
def t197827 : CertTree := (.conflictDup 3 7 7 10)
theorem t197827_ok : checkTreeNode 11 72 13 [2,1,0,7,4,5,10,12,8,6] [] [] t197827 = true := by
  decide +kernel
def t197826 : CertTree := (.conflictDup 0 3 5 7)
theorem t197826_ok : checkTreeNode 11 72 13 [2,1,12,7,4,5,10,0,8,6] [] [] t197826 = true := by
  decide +kernel
def t197825 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197825_ok : checkTreeNode 11 72 13 [2,1,0,7,4,5,10,0,8,6] [12] [] t197825 = true := by
  decide +kernel
def t197824 : CertTree := (.conflictDup 4 7 7 10)
theorem t197824_ok : checkTreeNode 11 72 13 [2,1,10,0,4,5,12,6,8,7] [] [] t197824 = true := by
  decide +kernel
def t197823 : CertTree := (.conflictDup 3 6 7 10)
theorem t197823_ok : checkTreeNode 11 72 13 [2,1,10,12,4,5,0,6,8,7] [] [] t197823 = true := by
  decide +kernel
def t197822 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197822_ok : checkTreeNode 11 72 13 [2,1,10,0,4,5,0,6,8,7] [12] [] t197822 = true := by
  decide +kernel
def t169807 : CertTree := (.conflictDup 3 6 6 8)
theorem t169807_ok : checkTreeNode 11 72 12 [2,1,0,10,4,5,11,8,7,6] [] [] t169807 = true := by
  decide +kernel
def t169806 : CertTree := (.conflictDup 2 4 7 10)
theorem t169806_ok : checkTreeNode 11 72 12 [2,1,11,10,4,5,0,8,7,6] [] [] t169806 = true := by
  decide +kernel
def t169805 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169805_ok : checkTreeNode 11 72 12 [2,1,0,10,4,5,0,8,7,6] [11] [] t169805 = true := by
  decide +kernel
def t169804 : CertTree := (.advance 3 5 t197835)
theorem t169804_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,10,11,7,6] [] [] t169804 = true := by
  dsimp only [t169804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197835_ok]
  decide +kernel
def t169803 : CertTree := (.conflictDup 2 4 4 7)
theorem t169803_ok : checkTreeNode 11 72 12 [2,1,11,8,4,5,10,0,7,6] [] [] t169803 = true := by
  decide +kernel
def t169802 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169802_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,10,0,7,6] [11] [] t169802 = true := by
  decide +kernel
def t169801 : CertTree := (.branch false t197832 [(3,t197833),(6,t197834)])
theorem t169801_ok : checkTreeNode 11 72 12 [2,1,10,0,4,5,0,7,8,6] [] [] t169801 = true := by
  dsimp only [t169801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197832_ok,t197833_ok,t197834_ok]
  decide +kernel
def t169800 : CertTree := (.advance 5 7 t197831)
theorem t169800_ok : checkTreeNode 11 72 12 [2,1,0,11,4,5,7,10,8,6] [] [] t169800 = true := by
  dsimp only [t169800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197831_ok]
  decide +kernel
def t169799 : CertTree := (.conflictDup 0 3 8 10)
theorem t169799_ok : checkTreeNode 11 72 12 [2,1,11,0,4,5,7,10,8,6] [] [] t169799 = true := by
  decide +kernel
def t169798 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169798_ok : checkTreeNode 11 72 12 [2,1,0,0,4,5,7,10,8,6] [11] [] t169798 = true := by
  decide +kernel
def t169797 : CertTree := (.branch false t197828 [(2,t197829),(6,t197830)])
theorem t169797_ok : checkTreeNode 11 72 12 [2,1,0,7,4,5,0,10,8,6] [] [] t169797 = true := by
  dsimp only [t169797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197828_ok,t197829_ok,t197830_ok]
  decide +kernel
def t169796 : CertTree := (.branch false t197825 [(2,t197826),(7,t197827)])
theorem t169796_ok : checkTreeNode 11 72 12 [2,1,0,7,4,5,10,0,8,6] [] [] t169796 = true := by
  dsimp only [t169796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197825_ok,t197826_ok,t197827_ok]
  decide +kernel
def t169795 : CertTree := (.conflictDup 3 5 5 7)
theorem t169795_ok : checkTreeNode 11 72 12 [2,1,0,11,4,5,10,8,6,7] [] [] t169795 = true := by
  decide +kernel
def t169794 : CertTree := (.conflictDup 0 3 7 9)
theorem t169794_ok : checkTreeNode 11 72 12 [2,1,11,0,4,5,10,8,6,7] [] [] t169794 = true := by
  decide +kernel
def t169793 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169793_ok : checkTreeNode 11 72 12 [2,1,0,0,4,5,10,8,6,7] [11] [] t169793 = true := by
  decide +kernel
def t169792 : CertTree := (.conflictDup 5 7 7 9)
theorem t169792_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,11,10,6,7] [] [] t169792 = true := by
  decide +kernel
def t169791 : CertTree := (.conflictDup 2 5 7 10)
theorem t169791_ok : checkTreeNode 11 72 12 [2,1,11,8,4,5,0,10,6,7] [] [] t169791 = true := by
  decide +kernel
def t169790 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169790_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,0,10,6,7] [11] [] t169790 = true := by
  decide +kernel
def t169789 : CertTree := (.conflictDup 3 6 7 9)
theorem t169789_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,10,11,6,7] [] [] t169789 = true := by
  decide +kernel
def t169788 : CertTree := (.conflictDup 2 4 4 7)
theorem t169788_ok : checkTreeNode 11 72 12 [2,1,11,8,4,5,10,0,6,7] [] [] t169788 = true := by
  decide +kernel
def t169787 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169787_ok : checkTreeNode 11 72 12 [2,1,0,8,4,5,10,0,6,7] [11] [] t169787 = true := by
  decide +kernel
def t169786 : CertTree := (.conflictDup 3 5 5 7)
theorem t169786_ok : checkTreeNode 11 72 12 [2,1,0,11,4,5,10,7,6,8] [] [] t169786 = true := by
  decide +kernel
def t169785 : CertTree := (.conflictDup 0 3 8 10)
theorem t169785_ok : checkTreeNode 11 72 12 [2,1,11,0,4,5,10,7,6,8] [] [] t169785 = true := by
  decide +kernel
def t169784 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169784_ok : checkTreeNode 11 72 12 [2,1,0,0,4,5,10,7,6,8] [11] [] t169784 = true := by
  decide +kernel
def t169783 : CertTree := (.branch false t197822 [(3,t197823),(6,t197824)])
theorem t169783_ok : checkTreeNode 11 72 12 [2,1,10,0,4,5,0,6,8,7] [] [] t169783 = true := by
  dsimp only [t169783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197822_ok,t197823_ok,t197824_ok]
  decide +kernel
def t169782 : CertTree := (.dual 12 [(1,p 0x34618830c2)] [])
theorem t169782_ok : checkTreeNode 11 72 12 [2,1,0,10,4,5,11,6,7,8] [] [] t169782 = true := by
  decide +kernel
def t169781 : CertTree := (.conflictDup 2 4 7 10)
theorem t169781_ok : checkTreeNode 11 72 12 [2,1,11,10,4,5,0,6,7,8] [] [] t169781 = true := by
  decide +kernel
def t169780 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169780_ok : checkTreeNode 11 72 12 [2,1,0,10,4,5,0,6,7,8] [11] [] t169780 = true := by
  decide +kernel
def t133251 : CertTree := (.conflictDup 5 7 7 9)
theorem t133251_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,8,7,6] [] [] t133251 = true := by
  decide +kernel
def t133250 : CertTree := (.branch false t169805 [(2,t169806),(6,t169807)])
theorem t133250_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,8,7,6] [] [] t133250 = true := by
  dsimp only [t133250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169805_ok,t169806_ok,t169807_ok]
  decide +kernel
def t133249 : CertTree := (.conflictDup 0 3 8 10)
theorem t133249_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,8,7,6] [] [] t133249 = true := by
  decide +kernel
def t133248 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133248_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,8,7,6] [10] [] t133248 = true := by
  decide +kernel
def t133247 : CertTree := (.conflictDup 3 6 7 9)
theorem t133247_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,10,7,6] [] [] t133247 = true := by
  decide +kernel
def t133246 : CertTree := (.branch false t169802 [(2,t169803),(7,t169804)])
theorem t133246_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,10,0,7,6] [] [] t133246 = true := by
  dsimp only [t133246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169802_ok,t169803_ok,t169804_ok]
  decide +kernel
def t133245 : CertTree := (.conflictDup 0 3 8 10)
theorem t133245_ok : checkTreeNode 11 72 11 [2,1,10,8,4,5,0,0,7,6] [] [] t133245 = true := by
  decide +kernel
def t133244 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133244_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,0,7,6] [10] [] t133244 = true := by
  decide +kernel
def t133243 : CertTree := (.conflictDup 5 7 7 9)
theorem t133243_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,7,8,6] [] [] t133243 = true := by
  decide +kernel
def t133242 : CertTree := (.conflictDup 3 5 8 10)
theorem t133242_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,7,8,6] [] [] t133242 = true := by
  decide +kernel
def t133241 : CertTree := (.advance 1 3 t169801)
theorem t133241_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,7,8,6] [] [] t133241 = true := by
  dsimp only [t133241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169801_ok]
  decide +kernel
def t133240 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133240_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,7,8,6] [10] [] t133240 = true := by
  decide +kernel
def t133239 : CertTree := (.conflictDup 4 7 7 9)
theorem t133239_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,8,7,10,6] [] [] t133239 = true := by
  decide +kernel
def t133238 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t133238_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,8,7,0,6] [] [] t133238 = true := by
  decide +kernel
def t133237 : CertTree := (.conflictDup 0 3 5 7)
theorem t133237_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,8,7,0,6] [] [] t133237 = true := by
  decide +kernel
def t133236 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t133236_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,8,7,0,6] [10] [] t133236 = true := by
  decide +kernel
def t133235 : CertTree := (.conflictDup 3 6 7 9)
theorem t133235_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,7,10,6] [] [] t133235 = true := by
  decide +kernel
def t133234 : CertTree := (.conflictDup 3 6 6 8)
theorem t133234_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,10,7,0,6] [] [] t133234 = true := by
  decide +kernel
def t133233 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t133233_ok : checkTreeNode 11 72 11 [2,1,10,8,4,5,0,7,0,6] [] [] t133233 = true := by
  decide +kernel
def t133232 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t133232_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,7,0,6] [10] [] t133232 = true := by
  decide +kernel
def t133231 : CertTree := (.branch false t169798 [(2,t169799),(3,t169800)])
theorem t133231_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,10,8,6] [] [] t133231 = true := by
  dsimp only [t133231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169798_ok,t169799_ok,t169800_ok]
  decide +kernel
def t133230 : CertTree := (.conflictDup 3 5 8 10)
theorem t133230_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,7,0,8,6] [] [] t133230 = true := by
  decide +kernel
def t133229 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t133229_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,7,0,8,6] [] [] t133229 = true := by
  decide +kernel
def t133228 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133228_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,0,8,6] [10] [] t133228 = true := by
  decide +kernel
def t133227 : CertTree := (.conflictDup 4 7 8 10)
theorem t133227_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,8,10,6] [] [] t133227 = true := by
  decide +kernel
def t133226 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t133226_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,7,8,0,6] [] [] t133226 = true := by
  decide +kernel
def t133225 : CertTree := (.dual 20 [(1,p 0x2a5250292714930a49488e41862083102),(5,p 0xa4a42108)] [])
theorem t133225_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,7,8,0,6] [] [] t133225 = true := by
  decide +kernel
def t133224 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t133224_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,8,0,6] [10] [] t133224 = true := by
  decide +kernel
def t133223 : CertTree := (.advance 3 5 t169797)
theorem t133223_ok : checkTreeNode 11 72 11 [2,1,0,7,4,5,0,10,8,6] [] [] t133223 = true := by
  dsimp only [t133223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169797_ok]
  decide +kernel
def t133222 : CertTree := (.advance 3 5 t169796)
theorem t133222_ok : checkTreeNode 11 72 11 [2,1,0,7,4,5,10,0,8,6] [] [] t133222 = true := by
  dsimp only [t133222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169796_ok]
  decide +kernel
def t133221 : CertTree := (.conflictDup 1 3 3 5)
theorem t133221_ok : checkTreeNode 11 72 11 [2,1,10,7,4,5,0,0,8,6] [] [] t133221 = true := by
  decide +kernel
def t133220 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133220_ok : checkTreeNode 11 72 11 [2,1,0,7,4,5,0,0,8,6] [10] [] t133220 = true := by
  decide +kernel
def t133219 : CertTree := (.branch false t169793 [(2,t169794),(3,t169795)])
theorem t133219_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,8,6,7] [] [] t133219 = true := by
  dsimp only [t133219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169793_ok,t169794_ok,t169795_ok]
  decide +kernel
def t133218 : CertTree := (.conflictDup 3 5 7 9)
theorem t133218_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,8,6,7] [] [] t133218 = true := by
  decide +kernel
def t133217 : CertTree := (.conflictDup 0 3 8 10)
theorem t133217_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,8,6,7] [] [] t133217 = true := by
  decide +kernel
def t133216 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133216_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,8,6,7] [10] [] t133216 = true := by
  decide +kernel
def t133215 : CertTree := (.branch false t169790 [(2,t169791),(6,t169792)])
theorem t133215_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,10,6,7] [] [] t133215 = true := by
  dsimp only [t133215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169790_ok,t169791_ok,t169792_ok]
  decide +kernel
def t133214 : CertTree := (.branch false t169787 [(2,t169788),(7,t169789)])
theorem t133214_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,10,0,6,7] [] [] t133214 = true := by
  dsimp only [t133214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169787_ok,t169788_ok,t169789_ok]
  decide +kernel
def t133213 : CertTree := (.conflictDup 0 3 8 10)
theorem t133213_ok : checkTreeNode 11 72 11 [2,1,10,8,4,5,0,0,6,7] [] [] t133213 = true := by
  decide +kernel
def t133212 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133212_ok : checkTreeNode 11 72 11 [2,1,0,8,4,5,0,0,6,7] [10] [] t133212 = true := by
  decide +kernel
def t133211 : CertTree := (.branch false t169784 [(2,t169785),(3,t169786)])
theorem t133211_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,7,6,8] [] [] t133211 = true := by
  dsimp only [t133211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169784_ok,t169785_ok,t169786_ok]
  decide +kernel
def t133210 : CertTree := (.conflictDup 3 5 8 10)
theorem t133210_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,7,6,8] [] [] t133210 = true := by
  decide +kernel
def t133209 : CertTree := (.conflictDup 0 3 7 9)
theorem t133209_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,7,6,8] [] [] t133209 = true := by
  decide +kernel
def t133208 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133208_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,7,6,8] [10] [] t133208 = true := by
  decide +kernel
def t133207 : CertTree := (.conflictDup 4 7 7 9)
theorem t133207_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,10,6,8] [] [] t133207 = true := by
  decide +kernel
def t133206 : CertTree := (.conflictDup 3 5 8 10)
theorem t133206_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,7,0,6,8] [] [] t133206 = true := by
  decide +kernel
def t133205 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t133205_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,7,0,6,8] [] [] t133205 = true := by
  decide +kernel
def t133204 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t133204_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,7,0,6,8] [10] [] t133204 = true := by
  decide +kernel
def t133203 : CertTree := (.conflictDup 5 7 8 10)
theorem t133203_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,6,8,7] [] [] t133203 = true := by
  decide +kernel
def t133202 : CertTree := (.conflictDup 3 5 7 9)
theorem t133202_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,6,8,7] [] [] t133202 = true := by
  decide +kernel
def t133201 : CertTree := (.advance 1 3 t169783)
theorem t133201_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,6,8,7] [] [] t133201 = true := by
  dsimp only [t133201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169783_ok]
  decide +kernel
def t133200 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133200_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,6,8,7] [10] [] t133200 = true := by
  decide +kernel
def t133199 : CertTree := (.conflictDup 5 7 8 10)
theorem t133199_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,10,6,7,8] [] [] t133199 = true := by
  decide +kernel
def t133198 : CertTree := (.branch false t169780 [(2,t169781),(6,t169782)])
theorem t133198_ok : checkTreeNode 11 72 11 [2,1,0,10,4,5,0,6,7,8] [] [] t133198 = true := by
  dsimp only [t133198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169780_ok,t169781_ok,t169782_ok]
  decide +kernel
def t133197 : CertTree := (.conflictDup 0 3 7 9)
theorem t133197_ok : checkTreeNode 11 72 11 [2,1,10,0,4,5,0,6,7,8] [] [] t133197 = true := by
  decide +kernel
def t133196 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133196_ok : checkTreeNode 11 72 11 [2,1,0,0,4,5,0,6,7,8] [10] [] t133196 = true := by
  decide +kernel
def t93546 : CertTree := (.branch false t133248 [(2,t133249),(3,t133250),(6,t133251)])
theorem t93546_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,8,7,6] [] [] t93546 = true := by
  dsimp only [t93546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133248_ok,t133249_ok,t133250_ok,t133251_ok]
  decide +kernel
def t93545 : CertTree := (.branch false t133244 [(2,t133245),(6,t133246),(7,t133247)])
theorem t93545_ok : checkTreeNode 11 72 10 [2,1,0,8,4,5,0,0,7,6] [] [] t93545 = true := by
  dsimp only [t93545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133244_ok,t133245_ok,t133246_ok,t133247_ok]
  decide +kernel
def t93544 : CertTree := (.branch false t133240 [(2,t133241),(3,t133242),(6,t133243)])
theorem t93544_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,7,8,6] [] [] t93544 = true := by
  dsimp only [t93544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133240_ok,t133241_ok,t133242_ok,t133243_ok]
  decide +kernel
def t93543 : CertTree := (.branch false t133236 [(2,t133237),(3,t133238),(8,t133239)])
theorem t93543_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,8,7,0,6] [] [] t93543 = true := by
  dsimp only [t93543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133236_ok,t133237_ok,t133238_ok,t133239_ok]
  decide +kernel
def t93542 : CertTree := (.branch false t133232 [(2,t133233),(6,t133234),(8,t133235)])
theorem t93542_ok : checkTreeNode 11 72 10 [2,1,0,8,4,5,0,7,0,6] [] [] t93542 = true := by
  dsimp only [t93542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133232_ok,t133233_ok,t133234_ok,t133235_ok]
  decide +kernel
def t93541 : CertTree := (.branch false t133228 [(2,t133229),(3,t133230),(7,t133231)])
theorem t93541_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,7,0,8,6] [] [] t93541 = true := by
  dsimp only [t93541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133228_ok,t133229_ok,t133230_ok,t133231_ok]
  decide +kernel
def t93540 : CertTree := (.branch false t133224 [(2,t133225),(3,t133226),(8,t133227)])
theorem t93540_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,7,8,0,6] [] [] t93540 = true := by
  dsimp only [t93540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133224_ok,t133225_ok,t133226_ok,t133227_ok]
  decide +kernel
def t93539 : CertTree := (.branch false t133220 [(2,t133221),(6,t133222),(7,t133223)])
theorem t93539_ok : checkTreeNode 11 72 10 [2,1,0,7,4,5,0,0,8,6] [] [] t93539 = true := by
  dsimp only [t93539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133220_ok,t133221_ok,t133222_ok,t133223_ok]
  decide +kernel
def t93538 : CertTree := (.branch false t133216 [(2,t133217),(3,t133218),(6,t133219)])
theorem t93538_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,8,6,7] [] [] t93538 = true := by
  dsimp only [t93538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133216_ok,t133217_ok,t133218_ok,t133219_ok]
  decide +kernel
def t93537 : CertTree := (.branch false t133212 [(2,t133213),(6,t133214),(7,t133215)])
theorem t93537_ok : checkTreeNode 11 72 10 [2,1,0,8,4,5,0,0,6,7] [] [] t93537 = true := by
  dsimp only [t93537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133212_ok,t133213_ok,t133214_ok,t133215_ok]
  decide +kernel
def t93536 : CertTree := (.branch false t133208 [(2,t133209),(3,t133210),(6,t133211)])
theorem t93536_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,7,6,8] [] [] t93536 = true := by
  dsimp only [t93536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133208_ok,t133209_ok,t133210_ok,t133211_ok]
  decide +kernel
def t93535 : CertTree := (.branch false t133204 [(2,t133205),(3,t133206),(7,t133207)])
theorem t93535_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,7,0,6,8] [] [] t93535 = true := by
  dsimp only [t93535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133204_ok,t133205_ok,t133206_ok,t133207_ok]
  decide +kernel
def t93534 : CertTree := (.branch false t133200 [(2,t133201),(3,t133202),(6,t133203)])
theorem t93534_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,6,8,7] [] [] t93534 = true := by
  dsimp only [t93534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133200_ok,t133201_ok,t133202_ok,t133203_ok]
  decide +kernel
def t93533 : CertTree := (.branch false t133196 [(2,t133197),(3,t133198),(6,t133199)])
theorem t93533_ok : checkTreeNode 11 72 10 [2,1,0,0,4,5,0,6,7,8] [] [] t93533 = true := by
  dsimp only [t93533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133196_ok,t133197_ok,t133198_ok,t133199_ok]
  decide +kernel
def t56699 : CertTree := (.advance 4 6 t93546)
theorem t56699_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,8,7,6] [] [] t56699 = true := by
  dsimp only [t56699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93546_ok]
  decide +kernel
def t56698 : CertTree := (.conflictDup 5 7 8 10)
theorem t56698_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,0,7,6] [] [] t56698 = true := by
  decide +kernel
def t56697 : CertTree := (.advance 4 6 t93545)
theorem t56697_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,0,7,6] [] [] t56697 = true := by
  dsimp only [t56697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93545_ok]
  decide +kernel
def t56696 : CertTree := (.conflictDup 1 3 4 6)
theorem t56696_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,0,7,6] [] [] t56696 = true := by
  decide +kernel
def t56695 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t56695_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,0,7,6] [8] [] t56695 = true := by
  decide +kernel
def t56694 : CertTree := (.advance 4 6 t93544)
theorem t56694_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,7,8,6] [] [] t56694 = true := by
  dsimp only [t56694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93544_ok]
  decide +kernel
def t56693 : CertTree := (.advance 4 6 t93543)
theorem t56693_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,7,0,6] [] [] t56693 = true := by
  dsimp only [t56693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93543_ok]
  decide +kernel
def t56692 : CertTree := (.advance 4 6 t93542)
theorem t56692_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,7,0,6] [] [] t56692 = true := by
  dsimp only [t56692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93542_ok]
  decide +kernel
def t56691 : CertTree := (.conflictDup 1 3 4 6)
theorem t56691_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,7,0,6] [] [] t56691 = true := by
  decide +kernel
def t56690 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56690_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,7,0,6] [8] [] t56690 = true := by
  decide +kernel
def t56689 : CertTree := (.advance 4 6 t93541)
theorem t56689_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,0,8,6] [] [] t56689 = true := by
  dsimp only [t56689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93541_ok]
  decide +kernel
def t56688 : CertTree := (.advance 4 6 t93540)
theorem t56688_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,8,0,6] [] [] t56688 = true := by
  dsimp only [t56688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93540_ok]
  decide +kernel
def t56687 : CertTree := (.conflictDup 3 5 5 7)
theorem t56687_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,7,0,0,6] [] [] t56687 = true := by
  decide +kernel
def t56686 : CertTree := (.conflictDup 1 3 4 6)
theorem t56686_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,7,0,0,6] [] [] t56686 = true := by
  decide +kernel
def t56685 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56685_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,0,0,6] [8] [] t56685 = true := by
  decide +kernel
def t56684 : CertTree := (.advance 4 6 t93539)
theorem t56684_ok : checkTreeNode 11 72 9 [2,1,0,7,4,5,0,0,8,6] [] [] t56684 = true := by
  dsimp only [t56684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93539_ok]
  decide +kernel
def t56683 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t56683_ok : checkTreeNode 11 72 9 [2,1,0,7,4,5,0,8,0,6] [] [] t56683 = true := by
  decide +kernel
def t56682 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56682_ok : checkTreeNode 11 72 9 [2,1,0,7,4,5,8,0,0,6] [] [] t56682 = true := by
  decide +kernel
def t56681 : CertTree := (.conflictDup 1 3 4 6)
theorem t56681_ok : checkTreeNode 11 72 9 [2,1,8,7,4,5,0,0,0,6] [] [] t56681 = true := by
  decide +kernel
def t56680 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56680_ok : checkTreeNode 11 72 9 [2,1,0,7,4,5,0,0,0,6] [8] [] t56680 = true := by
  decide +kernel
def t56679 : CertTree := (.advance 4 6 t93538)
theorem t56679_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,8,6,7] [] [] t56679 = true := by
  dsimp only [t56679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93538_ok]
  decide +kernel
def t56678 : CertTree := (.conflictDup 5 7 8 10)
theorem t56678_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,0,6,7] [] [] t56678 = true := by
  decide +kernel
def t56677 : CertTree := (.advance 4 6 t93537)
theorem t56677_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,0,6,7] [] [] t56677 = true := by
  dsimp only [t56677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93537_ok]
  decide +kernel
def t56676 : CertTree := (.conflictDup 1 3 4 6)
theorem t56676_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,0,6,7] [] [] t56676 = true := by
  decide +kernel
def t56675 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t56675_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,0,6,7] [8] [] t56675 = true := by
  decide +kernel
def t56674 : CertTree := (.advance 4 6 t93536)
theorem t56674_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,7,6,8] [] [] t56674 = true := by
  dsimp only [t56674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93536_ok]
  decide +kernel
def t56673 : CertTree := (.conflictDup 5 7 7 9)
theorem t56673_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,7,6,0] [] [] t56673 = true := by
  decide +kernel
def t56672 : CertTree := (.dual 9999 [(238,p 0xa94a48a520a94730839439c834618830c2),(476,p 0xa94a48a520a94730839439c834518828c2),(238,p 0xa94a48a520992730839439c834518828c2),(5715,p 0x5294)] [])
theorem t56672_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,7,6,0] [] [] t56672 = true := by
  decide +kernel
def t56671 : CertTree := (.conflictDup 1 3 4 6)
theorem t56671_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,7,6,0] [] [] t56671 = true := by
  decide +kernel
def t56670 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t56670_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,7,6,0] [8] [] t56670 = true := by
  decide +kernel
def t56669 : CertTree := (.advance 4 6 t93535)
theorem t56669_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,0,6,8] [] [] t56669 = true := by
  dsimp only [t56669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93535_ok]
  decide +kernel
def t56668 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56668_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,8,6,0] [] [] t56668 = true := by
  decide +kernel
def t56667 : CertTree := (.conflictDup 3 5 5 7)
theorem t56667_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,7,0,6,0] [] [] t56667 = true := by
  decide +kernel
def t56666 : CertTree := (.conflictDup 1 3 4 6)
theorem t56666_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,7,0,6,0] [] [] t56666 = true := by
  decide +kernel
def t56665 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t56665_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,7,0,6,0] [8] [] t56665 = true := by
  decide +kernel
def t56664 : CertTree := (.advance 4 6 t93534)
theorem t56664_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,6,8,7] [] [] t56664 = true := by
  dsimp only [t56664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93534_ok]
  decide +kernel
def t56663 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t56663_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,6,0,7] [] [] t56663 = true := by
  decide +kernel
def t56662 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t56662_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,6,0,7] [] [] t56662 = true := by
  decide +kernel
def t56661 : CertTree := (.conflictDup 1 3 4 6)
theorem t56661_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,6,0,7] [] [] t56661 = true := by
  decide +kernel
def t56660 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56660_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,6,0,7] [8] [] t56660 = true := by
  decide +kernel
def t56659 : CertTree := (.advance 4 6 t93533)
theorem t56659_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,6,7,8] [] [] t56659 = true := by
  dsimp only [t56659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93533_ok]
  decide +kernel
def t56658 : CertTree := (.conflictDup 5 7 7 9)
theorem t56658_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,8,6,7,0] [] [] t56658 = true := by
  decide +kernel
def t56657 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t56657_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,0,6,7,0] [] [] t56657 = true := by
  decide +kernel
def t56656 : CertTree := (.conflictDup 1 3 4 6)
theorem t56656_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,0,6,7,0] [] [] t56656 = true := by
  decide +kernel
def t56655 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t56655_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,0,6,7,0] [8] [] t56655 = true := by
  decide +kernel
def t56654 : CertTree := (.conflictDup 4 7 8 10)
theorem t56654_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,6,0,8,7] [] [] t56654 = true := by
  decide +kernel
def t56653 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa94940b1c318818c2)] [])
theorem t56653_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,6,8,0,7] [] [] t56653 = true := by
  decide +kernel
def t56652 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56652_ok : checkTreeNode 11 72 9 [2,1,0,8,4,5,6,0,0,7] [] [] t56652 = true := by
  decide +kernel
def t56651 : CertTree := (.conflictDup 0 3 5 7)
theorem t56651_ok : checkTreeNode 11 72 9 [2,1,8,0,4,5,6,0,0,7] [] [] t56651 = true := by
  decide +kernel
def t56650 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56650_ok : checkTreeNode 11 72 9 [2,1,0,0,4,5,6,0,0,7] [8] [] t56650 = true := by
  decide +kernel
def t29165 : CertTree := (.branch false t56695 [(2,t56696),(3,t56697),(6,t56698),(7,t56699)])
theorem t29165_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,0,7,6] [] [] t29165 = true := by
  dsimp only [t29165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56695_ok,t56696_ok,t56697_ok,t56698_ok,t56699_ok]
  decide +kernel
def t29164 : CertTree := (.branch false t56690 [(2,t56691),(3,t56692),(6,t56693),(8,t56694)])
theorem t29164_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,7,0,6] [] [] t29164 = true := by
  dsimp only [t29164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56690_ok,t56691_ok,t56692_ok,t56693_ok,t56694_ok]
  decide +kernel
def t29163 : CertTree := (.branch false t56685 [(2,t56686),(3,t56687),(7,t56688),(8,t56689)])
theorem t29163_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,7,0,0,6] [] [] t29163 = true := by
  dsimp only [t29163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56685_ok,t56686_ok,t56687_ok,t56688_ok,t56689_ok]
  decide +kernel
def t29162 : CertTree := (.branch false t56680 [(2,t56681),(6,t56682),(7,t56683),(8,t56684)])
theorem t29162_ok : checkTreeNode 11 72 8 [2,1,0,7,4,5,0,0,0,6] [] [] t29162 = true := by
  dsimp only [t29162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56680_ok,t56681_ok,t56682_ok,t56683_ok,t56684_ok]
  decide +kernel
def t29161 : CertTree := (.dual 9999 [(833,p 0xaaa88e730739468c41862083102),(6667,p 0x9a239ce)] [])
theorem t29161_ok : checkTreeNode 11 72 8 [2,1,7,0,4,5,0,0,0,6] [] [] t29161 = true := by
  decide +kernel
def t29160 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29160_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,0,0,6] [7] [] t29160 = true := by
  decide +kernel
def t29159 : CertTree := (.branch false t56675 [(2,t56676),(3,t56677),(6,t56678),(7,t56679)])
theorem t29159_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,0,6,7] [] [] t29159 = true := by
  dsimp only [t29159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56675_ok,t56676_ok,t56677_ok,t56678_ok,t56679_ok]
  decide +kernel
def t29158 : CertTree := (.branch false t56670 [(2,t56671),(3,t56672),(6,t56673),(9,t56674)])
theorem t29158_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,7,6,0] [] [] t29158 = true := by
  dsimp only [t29158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56670_ok,t56671_ok,t56672_ok,t56673_ok,t56674_ok]
  decide +kernel
def t29157 : CertTree := (.branch false t56665 [(2,t56666),(3,t56667),(7,t56668),(9,t56669)])
theorem t29157_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,7,0,6,0] [] [] t29157 = true := by
  dsimp only [t29157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56665_ok,t56666_ok,t56667_ok,t56668_ok,t56669_ok]
  decide +kernel
def t29156 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t29156_ok : checkTreeNode 11 72 8 [2,1,0,7,4,5,0,0,6,0] [] [] t29156 = true := by
  decide +kernel
def t29155 : CertTree := (.dual 10002 [(244,p 0x1529492a992730739478c41862083102),(732,p 0x2a52924cf1ce61a2106),(2683,p 0xa94a4933c73982108),(731,p 0x2a52924c739c2108),(488,p 0xa94a48739c2108)] [])
theorem t29155_ok : checkTreeNode 11 72 8 [2,1,7,0,4,5,0,0,6,0] [] [] t29155 = true := by
  decide +kernel
def t29154 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t29154_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,0,6,0] [7] [] t29154 = true := by
  decide +kernel
def t29153 : CertTree := (.branch false t56660 [(2,t56661),(3,t56662),(6,t56663),(8,t56664)])
theorem t29153_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,6,0,7] [] [] t29153 = true := by
  dsimp only [t29153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56660_ok,t56661_ok,t56662_ok,t56663_ok,t56664_ok]
  decide +kernel
def t29152 : CertTree := (.branch false t56655 [(2,t56656),(3,t56657),(6,t56658),(9,t56659)])
theorem t29152_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,6,7,0] [] [] t29152 = true := by
  dsimp only [t29152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56655_ok,t56656_ok,t56657_ok,t56658_ok,t56659_ok]
  decide +kernel
def t29151 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29151_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,7,6,0,0] [] [] t29151 = true := by
  decide +kernel
def t29150 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29150_ok : checkTreeNode 11 72 8 [2,1,0,7,4,5,0,6,0,0] [] [] t29150 = true := by
  decide +kernel
def t29149 : CertTree := (.dual 9996 [(714,p 0x1554a4a0a94730a39478e41862083102),(715,p 0xaaa4a50),(3571,p 0x5294)] [])
theorem t29149_ok : checkTreeNode 11 72 8 [2,1,7,0,4,5,0,6,0,0] [] [] t29149 = true := by
  decide +kernel
def t29148 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29148_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,0,6,0,0] [7] [] t29148 = true := by
  decide +kernel
def t29147 : CertTree := (.branch false t56650 [(2,t56651),(3,t56652),(7,t56653),(8,t56654)])
theorem t29147_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,6,0,0,7] [] [] t29147 = true := by
  dsimp only [t29147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56650_ok,t56651_ok,t56652_ok,t56653_ok,t56654_ok]
  decide +kernel
def t29146 : CertTree := (.dual 9997 [(175,p 0x1529492a520e29061482913c718838c2),(351,p 0x1529492a520e290614829134618830c2),(1053,p 0x54a524990838b1c318818c2)] [])
theorem t29146_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,6,0,7,0] [] [] t29146 = true := by
  decide +kernel
def t29145 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t29145_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,6,7,0,0] [] [] t29145 = true := by
  decide +kernel
def t29144 : CertTree := (.conflictDup 3 5 5 7)
theorem t29144_ok : checkTreeNode 11 72 8 [2,1,0,7,4,5,6,0,0,0] [] [] t29144 = true := by
  decide +kernel
def t29143 : CertTree := (.dual 10000 [(667,p 0x15555290710830841468a41852082902),(666,p 0x2aaaa4a0e2c520c2904),(1334,p 0xaaa4210),(666,p 0x5294)] [])
theorem t29143_ok : checkTreeNode 11 72 8 [2,1,7,0,4,5,6,0,0,0] [] [] t29143 = true := by
  decide +kernel
def t29142 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29142_ok : checkTreeNode 11 72 8 [2,1,0,0,4,5,6,0,0,0] [7] [] t29142 = true := by
  decide +kernel
def t12143 : CertTree := (.branch false t29160 [(2,t29161),(3,t29162),(6,t29163),(7,t29164),(8,t29165)])
theorem t12143_ok : checkTreeNode 11 72 7 [2,1,0,0,4,5,0,0,0,6] [] [] t12143 = true := by
  dsimp only [t12143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29160_ok,t29161_ok,t29162_ok,t29163_ok,t29164_ok,t29165_ok]
  decide +kernel
def t12142 : CertTree := (.branch false t29154 [(2,t29155),(3,t29156),(6,t29157),(7,t29158),(9,t29159)])
theorem t12142_ok : checkTreeNode 11 72 7 [2,1,0,0,4,5,0,0,6,0] [] [] t12142 = true := by
  dsimp only [t12142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29154_ok,t29155_ok,t29156_ok,t29157_ok,t29158_ok,t29159_ok]
  decide +kernel
def t12141 : CertTree := (.branch false t29148 [(2,t29149),(3,t29150),(6,t29151),(8,t29152),(9,t29153)])
theorem t12141_ok : checkTreeNode 11 72 7 [2,1,0,0,4,5,0,6,0,0] [] [] t12141 = true := by
  dsimp only [t12141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29148_ok,t29149_ok,t29150_ok,t29151_ok,t29152_ok,t29153_ok]
  decide +kernel
def t12140 : CertTree := (.branch false t29142 [(2,t29143),(3,t29144),(7,t29145),(8,t29146),(9,t29147)])
theorem t12140_ok : checkTreeNode 11 72 7 [2,1,0,0,4,5,6,0,0,0] [] [] t12140 = true := by
  dsimp only [t12140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29142_ok,t29143_ok,t29144_ok,t29145_ok,t29146_ok,t29147_ok]
  decide +kernel
def t12139 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12139_ok : checkTreeNode 11 72 7 [2,1,0,6,4,5,0,0,0,0] [] [] t12139 = true := by
  decide +kernel
def t12138 : CertTree := (.conflictDup 0 3 4 6)
theorem t12138_ok : checkTreeNode 11 72 7 [2,1,6,0,4,5,0,0,0,0] [] [] t12138 = true := by
  decide +kernel
def t12137 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t12137_ok : checkTreeNode 11 72 7 [2,1,0,0,4,5,0,0,0,0] [6] [] t12137 = true := by
  decide +kernel
def t3813 : CertTree := (.branch false t12137 [(2,t12138),(3,t12139),(6,t12140),(7,t12141),(8,t12142),(9,t12143)])
theorem t3813_ok : checkTreeNode 11 72 6 [2,1,0,0,4,5,0,0,0,0] [] [] t3813 = true := by
  dsimp only [t3813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12137_ok,t12138_ok,t12139_ok,t12140_ok,t12141_ok,t12142_ok,t12143_ok]
  decide +kernel
end Pure11L72
