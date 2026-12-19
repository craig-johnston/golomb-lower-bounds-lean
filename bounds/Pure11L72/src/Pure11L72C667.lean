import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226172 : CertTree := (.conflictDup 2 4 6 9)
theorem t226172_ok : checkTreeNode 11 72 16 [1,3,15,10,6,2,11,9,5,7] [] [] t226172 = true := by
  decide +kernel
def t226171 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226171_ok : checkTreeNode 11 72 16 [1,3,0,10,6,2,11,9,5,7] [15] [] t226171 = true := by
  decide +kernel
def t221107 : CertTree := (.branch false t226171 [(2,t226172)])
theorem t221107_ok : checkTreeNode 11 72 15 [1,3,0,10,6,2,11,9,5,7] [] [] t221107 = true := by
  dsimp only [t221107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226171_ok,t226172_ok]
  decide +kernel
def t209432 : CertTree := (.conflictDup 3 6 6 8)
theorem t209432_ok : checkTreeNode 11 72 14 [1,3,0,9,8,2,13,6,5,7] [] [] t209432 = true := by
  decide +kernel
def t209431 : CertTree := (.conflictDup 0 3 3 5)
theorem t209431_ok : checkTreeNode 11 72 14 [1,3,13,9,8,2,0,6,5,7] [] [] t209431 = true := by
  decide +kernel
def t209430 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t209430_ok : checkTreeNode 11 72 14 [1,3,0,9,8,2,0,6,5,7] [13] [] t209430 = true := by
  decide +kernel
def t209429 : CertTree := (.conflictDup 3 5 6 8)
theorem t209429_ok : checkTreeNode 11 72 14 [1,3,0,10,9,2,6,13,5,7] [] [] t209429 = true := by
  decide +kernel
def t209428 : CertTree := (.conflictDup 0 3 4 7)
theorem t209428_ok : checkTreeNode 11 72 14 [1,3,13,10,9,2,6,0,5,7] [] [] t209428 = true := by
  decide +kernel
def t209427 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209427_ok : checkTreeNode 11 72 14 [1,3,0,10,9,2,6,0,5,7] [13] [] t209427 = true := by
  decide +kernel
def t209426 : CertTree := (.advance 7 9 t221107)
theorem t209426_ok : checkTreeNode 11 72 14 [1,3,0,10,6,2,11,9,5,7] [] [] t209426 = true := by
  dsimp only [t209426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221107_ok]
  decide +kernel
def t209425 : CertTree := (.conflictDup 3 5 6 8)
theorem t209425_ok : checkTreeNode 11 72 14 [1,3,0,13,6,2,9,10,5,7] [] [] t209425 = true := by
  decide +kernel
def t209424 : CertTree := (.conflictDup 0 3 4 7)
theorem t209424_ok : checkTreeNode 11 72 14 [1,3,13,0,6,2,9,10,5,7] [] [] t209424 = true := by
  decide +kernel
def t209423 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209423_ok : checkTreeNode 11 72 14 [1,3,0,0,6,2,9,10,5,7] [13] [] t209423 = true := by
  decide +kernel
def t209422 : CertTree := (.conflictDup 3 6 7 9)
theorem t209422_ok : checkTreeNode 11 72 14 [1,3,0,10,6,2,9,13,5,7] [] [] t209422 = true := by
  decide +kernel
def t209421 : CertTree := (.conflictDup 0 3 4 7)
theorem t209421_ok : checkTreeNode 11 72 14 [1,3,13,10,6,2,9,0,5,7] [] [] t209421 = true := by
  decide +kernel
def t209420 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209420_ok : checkTreeNode 11 72 14 [1,3,0,10,6,2,9,0,5,7] [13] [] t209420 = true := by
  decide +kernel
def t209419 : CertTree := (.conflictDup 3 7 7 10)
theorem t209419_ok : checkTreeNode 11 72 14 [1,3,0,6,9,2,8,13,5,7] [] [] t209419 = true := by
  decide +kernel
def t209418 : CertTree := (.conflictDup 2 4 4 7)
theorem t209418_ok : checkTreeNode 11 72 14 [1,3,13,6,9,2,8,0,5,7] [] [] t209418 = true := by
  decide +kernel
def t209417 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209417_ok : checkTreeNode 11 72 14 [1,3,0,6,9,2,8,0,5,7] [13] [] t209417 = true := by
  decide +kernel
def t209416 : CertTree := (.conflictDup 3 7 7 10)
theorem t209416_ok : checkTreeNode 11 72 14 [1,3,0,6,8,2,9,13,5,7] [] [] t209416 = true := by
  decide +kernel
def t209415 : CertTree := (.conflictDup 2 4 4 7)
theorem t209415_ok : checkTreeNode 11 72 14 [1,3,13,6,8,2,9,0,5,7] [] [] t209415 = true := by
  decide +kernel
def t209414 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209414_ok : checkTreeNode 11 72 14 [1,3,0,6,8,2,9,0,5,7] [13] [] t209414 = true := by
  decide +kernel
def t187054 : CertTree := (.branch false t209430 [(2,t209431),(6,t209432)])
theorem t187054_ok : checkTreeNode 11 72 13 [1,3,0,9,8,2,0,6,5,7] [] [] t187054 = true := by
  dsimp only [t187054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209430_ok,t209431_ok,t209432_ok]
  decide +kernel
def t187053 : CertTree := (.conflictDup 5 7 8 10)
theorem t187053_ok : checkTreeNode 11 72 13 [1,3,0,7,8,2,12,6,5,9] [] [] t187053 = true := by
  decide +kernel
def t187052 : CertTree := (.conflictDup 1 3 3 5)
theorem t187052_ok : checkTreeNode 11 72 13 [1,3,12,7,8,2,0,6,5,9] [] [] t187052 = true := by
  decide +kernel
def t187051 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187051_ok : checkTreeNode 11 72 13 [1,3,0,7,8,2,0,6,5,9] [12] [] t187051 = true := by
  decide +kernel
def t187050 : CertTree := (.branch false t209427 [(2,t209428),(7,t209429)])
theorem t187050_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,6,0,5,7] [] [] t187050 = true := by
  dsimp only [t187050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209427_ok,t209428_ok,t209429_ok]
  decide +kernel
def t187049 : CertTree := (.advance 5 7 t209426)
theorem t187049_ok : checkTreeNode 11 72 13 [1,3,0,10,6,2,11,9,5,7] [] [] t187049 = true := by
  dsimp only [t187049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209426_ok]
  decide +kernel
def t187048 : CertTree := (.branch false t209423 [(2,t209424),(3,t209425)])
theorem t187048_ok : checkTreeNode 11 72 13 [1,3,0,0,6,2,9,10,5,7] [] [] t187048 = true := by
  dsimp only [t187048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209423_ok,t209424_ok,t209425_ok]
  decide +kernel
def t187047 : CertTree := (.branch false t209420 [(2,t209421),(7,t209422)])
theorem t187047_ok : checkTreeNode 11 72 13 [1,3,0,10,6,2,9,0,5,7] [] [] t187047 = true := by
  dsimp only [t187047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209420_ok,t209421_ok,t209422_ok]
  decide +kernel
def t187046 : CertTree := (.branch false t209417 [(2,t209418),(7,t209419)])
theorem t187046_ok : checkTreeNode 11 72 13 [1,3,0,6,9,2,8,0,5,7] [] [] t187046 = true := by
  dsimp only [t187046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209417_ok,t209418_ok,t209419_ok]
  decide +kernel
def t187045 : CertTree := (.branch false t209414 [(2,t209415),(7,t209416)])
theorem t187045_ok : checkTreeNode 11 72 13 [1,3,0,6,8,2,9,0,5,7] [] [] t187045 = true := by
  dsimp only [t187045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209414_ok,t209415_ok,t209416_ok]
  decide +kernel
def t155942 : CertTree := (.advance 8 10 t187054)
theorem t155942_ok : checkTreeNode 11 72 12 [1,3,0,9,8,2,0,6,5,7] [] [] t155942 = true := by
  dsimp only [t155942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187054_ok]
  decide +kernel
def t155941 : CertTree := (.branch false t187051 [(2,t187052),(6,t187053)])
theorem t155941_ok : checkTreeNode 11 72 12 [1,3,0,7,8,2,0,6,5,9] [] [] t155941 = true := by
  dsimp only [t155941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187051_ok,t187052_ok,t187053_ok]
  decide +kernel
def t155940 : CertTree := (.advance 8 10 t187050)
theorem t155940_ok : checkTreeNode 11 72 12 [1,3,0,10,9,2,6,0,5,7] [] [] t155940 = true := by
  dsimp only [t155940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187050_ok]
  decide +kernel
def t155939 : CertTree := (.conflictDup 3 6 7 10)
theorem t155939_ok : checkTreeNode 11 72 12 [1,3,0,9,11,2,6,10,5,7] [] [] t155939 = true := by
  decide +kernel
def t155938 : CertTree := (.conflictDup 0 3 7 9)
theorem t155938_ok : checkTreeNode 11 72 12 [1,3,11,9,0,2,6,10,5,7] [] [] t155938 = true := by
  decide +kernel
def t155937 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155937_ok : checkTreeNode 11 72 12 [1,3,0,9,0,2,6,10,5,7] [11] [] t155937 = true := by
  decide +kernel
def t155936 : CertTree := (.conflictDup 0 4 7 10)
theorem t155936_ok : checkTreeNode 11 72 12 [1,3,10,9,0,2,6,11,5,7] [] [] t155936 = true := by
  decide +kernel
def t155935 : CertTree := (.conflictDup 2 4 4 7)
theorem t155935_ok : checkTreeNode 11 72 12 [1,3,10,9,11,2,6,0,5,7] [] [] t155935 = true := by
  decide +kernel
def t155934 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t155934_ok : checkTreeNode 11 72 12 [1,3,10,9,0,2,6,0,5,7] [11] [] t155934 = true := by
  decide +kernel
def t155933 : CertTree := (.advance 8 10 t187049)
theorem t155933_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,11,9,5,7] [] [] t155933 = true := by
  dsimp only [t155933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187049_ok]
  decide +kernel
def t155932 : CertTree := (.conflictDup 2 4 7 10)
theorem t155932_ok : checkTreeNode 11 72 12 [1,3,11,10,6,2,0,9,5,7] [] [] t155932 = true := by
  decide +kernel
def t155931 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t155931_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,0,9,5,7] [11] [] t155931 = true := by
  decide +kernel
def t155930 : CertTree := (.advance 8 10 t187048)
theorem t155930_ok : checkTreeNode 11 72 12 [1,3,0,0,6,2,9,10,5,7] [] [] t155930 = true := by
  dsimp only [t155930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187048_ok]
  decide +kernel
def t155929 : CertTree := (.advance 8 10 t187047)
theorem t155929_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,9,0,5,7] [] [] t155929 = true := by
  dsimp only [t155929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187047_ok]
  decide +kernel
def t155928 : CertTree := (.conflictDup 3 6 6 8)
theorem t155928_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,11,7,5,9] [] [] t155928 = true := by
  decide +kernel
def t155927 : CertTree := (.conflictDup 1 3 8 10)
theorem t155927_ok : checkTreeNode 11 72 12 [1,3,11,10,6,2,0,7,5,9] [] [] t155927 = true := by
  decide +kernel
def t155926 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t155926_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,0,7,5,9] [11] [] t155926 = true := by
  decide +kernel
def t155925 : CertTree := (.conflictDup 4 7 7 10)
theorem t155925_ok : checkTreeNode 11 72 12 [1,3,0,6,11,2,8,9,5,7] [] [] t155925 = true := by
  decide +kernel
def t155924 : CertTree := (.conflictDup 0 4 7 10)
theorem t155924_ok : checkTreeNode 11 72 12 [1,3,11,6,0,2,8,9,5,7] [] [] t155924 = true := by
  decide +kernel
def t155923 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155923_ok : checkTreeNode 11 72 12 [1,3,0,6,0,2,8,9,5,7] [11] [] t155923 = true := by
  decide +kernel
def t155922 : CertTree := (.advance 8 10 t187046)
theorem t155922_ok : checkTreeNode 11 72 12 [1,3,0,6,9,2,8,0,5,7] [] [] t155922 = true := by
  dsimp only [t155922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187046_ok]
  decide +kernel
def t155921 : CertTree := (.advance 8 10 t187045)
theorem t155921_ok : checkTreeNode 11 72 12 [1,3,0,6,8,2,9,0,5,7] [] [] t155921 = true := by
  dsimp only [t155921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187045_ok]
  decide +kernel
def t155920 : CertTree := (.conflictDup 3 5 7 9)
theorem t155920_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,11,5,8] [] [] t155920 = true := by
  decide +kernel
def t155919 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t155919_ok : checkTreeNode 11 72 12 [1,3,11,6,10,2,7,0,5,8] [] [] t155919 = true := by
  decide +kernel
def t155918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155918_ok : checkTreeNode 11 72 12 [1,3,0,6,10,2,7,0,5,8] [11] [] t155918 = true := by
  decide +kernel
def t118648 : CertTree := (.advance 7 9 t155942)
theorem t118648_ok : checkTreeNode 11 72 11 [1,3,0,9,8,2,0,6,5,7] [] [] t118648 = true := by
  dsimp only [t118648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155942_ok]
  decide +kernel
def t118647 : CertTree := (.conflictDup 4 7 7 10)
theorem t118647_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,10,6,5,8] [] [] t118647 = true := by
  decide +kernel
def t118646 : CertTree := (.conflictDup 3 6 7 10)
theorem t118646_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,0,6,5,8] [] [] t118646 = true := by
  decide +kernel
def t118645 : CertTree := (.conflictDup 1 3 8 10)
theorem t118645_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,0,6,5,8] [] [] t118645 = true := by
  decide +kernel
def t118644 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118644_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,0,6,5,8] [10] [] t118644 = true := by
  decide +kernel
def t118643 : CertTree := (.advance 7 9 t155941)
theorem t118643_ok : checkTreeNode 11 72 11 [1,3,0,7,8,2,0,6,5,9] [] [] t118643 = true := by
  dsimp only [t118643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155941_ok]
  decide +kernel
def t118642 : CertTree := (.dual 10001 [(1429,p 0xd1c318818c2),(1428,p 0xb1c318818c2),(1429,p 0x1618c6)] [])
theorem t118642_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,10,5,7] [] [] t118642 = true := by
  decide +kernel
def t118641 : CertTree := (.advance 4 6 t155940)
theorem t118641_ok : checkTreeNode 11 72 11 [1,3,0,10,9,2,6,0,5,7] [] [] t118641 = true := by
  dsimp only [t118641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155940_ok]
  decide +kernel
def t118640 : CertTree := (.dual 4 [(1,p 0x99083884182108),(3,p 0x2108)] [])
theorem t118640_ok : checkTreeNode 11 72 11 [1,3,10,0,9,2,6,0,5,7] [] [] t118640 = true := by
  decide +kernel
def t118639 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118639_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,0,5,7] [10] [] t118639 = true := by
  decide +kernel
def t118638 : CertTree := (.branch false t155937 [(2,t155938),(4,t155939)])
theorem t118638_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,10,5,7] [] [] t118638 = true := by
  dsimp only [t118638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155937_ok,t155938_ok,t155939_ok]
  decide +kernel
def t118637 : CertTree := (.conflictDup 4 6 8 10)
theorem t118637_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,6,0,5,7] [] [] t118637 = true := by
  decide +kernel
def t118636 : CertTree := (.branch false t155934 [(4,t155935),(7,t155936)])
theorem t118636_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,6,0,5,7] [] [] t118636 = true := by
  dsimp only [t118636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155934_ok,t155935_ok,t155936_ok]
  decide +kernel
def t118635 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118635_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,0,5,7] [10] [] t118635 = true := by
  decide +kernel
def t118634 : CertTree := (.conflictDup 5 7 8 10)
theorem t118634_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,9,5,7] [] [] t118634 = true := by
  decide +kernel
def t118633 : CertTree := (.branch false t155931 [(2,t155932),(6,t155933)])
theorem t118633_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,9,5,7] [] [] t118633 = true := by
  dsimp only [t118633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155931_ok,t155932_ok,t155933_ok]
  decide +kernel
def t118632 : CertTree := (.conflictDup 0 3 7 9)
theorem t118632_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,9,5,7] [] [] t118632 = true := by
  decide +kernel
def t118631 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118631_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,9,5,7] [10] [] t118631 = true := by
  decide +kernel
def t118630 : CertTree := (.advance 5 7 t155930)
theorem t118630_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,10,5,7] [] [] t118630 = true := by
  dsimp only [t118630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155930_ok]
  decide +kernel
def t118629 : CertTree := (.advance 5 7 t155929)
theorem t118629_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,9,0,5,7] [] [] t118629 = true := by
  dsimp only [t118629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155929_ok]
  decide +kernel
def t118628 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t118628_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,9,0,5,7] [] [] t118628 = true := by
  decide +kernel
def t118627 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118627_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,0,5,7] [10] [] t118627 = true := by
  decide +kernel
def t118626 : CertTree := (.conflictDup 3 5 7 9)
theorem t118626_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,10,5,7] [] [] t118626 = true := by
  decide +kernel
def t118625 : CertTree := (.conflictDup 5 7 8 10)
theorem t118625_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,10,0,5,7] [] [] t118625 = true := by
  decide +kernel
def t118624 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t118624_ok : checkTreeNode 11 72 11 [1,3,10,9,6,2,0,0,5,7] [] [] t118624 = true := by
  decide +kernel
def t118623 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118623_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,0,5,7] [10] [] t118623 = true := by
  decide +kernel
def t118622 : CertTree := (.conflictDup 5 7 7 9)
theorem t118622_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,7,5,9] [] [] t118622 = true := by
  decide +kernel
def t118621 : CertTree := (.branch false t155926 [(2,t155927),(6,t155928)])
theorem t118621_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,7,5,9] [] [] t118621 = true := by
  dsimp only [t118621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155926_ok,t155927_ok,t155928_ok]
  decide +kernel
def t118620 : CertTree := (.conflictDup 0 3 8 10)
theorem t118620_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,7,5,9] [] [] t118620 = true := by
  decide +kernel
def t118619 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118619_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,7,5,9] [10] [] t118619 = true := by
  decide +kernel
def t118618 : CertTree := (.conflictDup 4 6 8 10)
theorem t118618_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,9,8,5,7] [] [] t118618 = true := by
  decide +kernel
def t118617 : CertTree := (.conflictDup 0 4 7 10)
theorem t118617_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,9,8,5,7] [] [] t118617 = true := by
  decide +kernel
def t118616 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118616_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,9,8,5,7] [10] [] t118616 = true := by
  decide +kernel
def t118615 : CertTree := (.conflictDup 5 7 8 10)
theorem t118615_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,10,8,5,7] [] [] t118615 = true := by
  decide +kernel
def t118614 : CertTree := (.conflictDup 0 4 7 10)
theorem t118614_ok : checkTreeNode 11 72 11 [1,3,10,6,9,2,0,8,5,7] [] [] t118614 = true := by
  decide +kernel
def t118613 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118613_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,0,8,5,7] [10] [] t118613 = true := by
  decide +kernel
def t118612 : CertTree := (.branch false t155923 [(2,t155924),(4,t155925)])
theorem t118612_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,8,9,5,7] [] [] t118612 = true := by
  dsimp only [t118612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155923_ok,t155924_ok,t155925_ok]
  decide +kernel
def t118611 : CertTree := (.advance 4 6 t155922)
theorem t118611_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,8,0,5,7] [] [] t118611 = true := by
  dsimp only [t118611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155922_ok]
  decide +kernel
def t118610 : CertTree := (.advance 5 7 t155921)
theorem t118610_ok : checkTreeNode 11 72 11 [1,3,0,6,8,2,9,0,5,7] [] [] t118610 = true := by
  dsimp only [t118610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155921_ok]
  decide +kernel
def t118609 : CertTree := (.conflictDup 5 7 7 9)
theorem t118609_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,10,7,5,8] [] [] t118609 = true := by
  decide +kernel
def t118608 : CertTree := (.conflictDup 1 3 8 10)
theorem t118608_ok : checkTreeNode 11 72 11 [1,3,10,6,9,2,0,7,5,8] [] [] t118608 = true := by
  decide +kernel
def t118607 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118607_ok : checkTreeNode 11 72 11 [1,3,0,6,9,2,0,7,5,8] [10] [] t118607 = true := by
  decide +kernel
def t118606 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t118606_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,10,5,8] [] [] t118606 = true := by
  decide +kernel
def t118605 : CertTree := (.branch false t155918 [(2,t155919),(7,t155920)])
theorem t118605_ok : checkTreeNode 11 72 11 [1,3,0,6,10,2,7,0,5,8] [] [] t118605 = true := by
  dsimp only [t118605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155918_ok,t155919_ok,t155920_ok]
  decide +kernel
def t118604 : CertTree := (.conflictDup 1 3 8 10)
theorem t118604_ok : checkTreeNode 11 72 11 [1,3,10,6,0,2,7,0,5,8] [] [] t118604 = true := by
  decide +kernel
def t118603 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118603_ok : checkTreeNode 11 72 11 [1,3,0,6,0,2,7,0,5,8] [10] [] t118603 = true := by
  decide +kernel
def t80091 : CertTree := (.conflictDup 5 7 7 9)
theorem t80091_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,9,6,5,7] [] [] t80091 = true := by
  decide +kernel
def t80090 : CertTree := (.advance 4 6 t118648)
theorem t80090_ok : checkTreeNode 11 72 10 [1,3,0,9,8,2,0,6,5,7] [] [] t80090 = true := by
  dsimp only [t80090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118648_ok]
  decide +kernel
def t80089 : CertTree := (.conflictDup 1 3 8 10)
theorem t80089_ok : checkTreeNode 11 72 10 [1,3,9,0,8,2,0,6,5,7] [] [] t80089 = true := by
  decide +kernel
def t80088 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80088_ok : checkTreeNode 11 72 10 [1,3,0,0,8,2,0,6,5,7] [9] [] t80088 = true := by
  decide +kernel
def t80087 : CertTree := (.conflictDup 5 7 7 9)
theorem t80087_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,9,6,5,7] [] [] t80087 = true := by
  decide +kernel
def t80086 : CertTree := (.conflictDup 4 6 7 9)
theorem t80086_ok : checkTreeNode 11 72 10 [1,3,0,8,9,2,0,6,5,7] [] [] t80086 = true := by
  decide +kernel
def t80085 : CertTree := (.conflictDup 1 3 8 10)
theorem t80085_ok : checkTreeNode 11 72 10 [1,3,9,8,0,2,0,6,5,7] [] [] t80085 = true := by
  decide +kernel
def t80084 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80084_ok : checkTreeNode 11 72 10 [1,3,0,8,0,2,0,6,5,7] [9] [] t80084 = true := by
  decide +kernel
def t80083 : CertTree := (.branch false t118644 [(2,t118645),(3,t118646),(6,t118647)])
theorem t80083_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,0,6,5,8] [] [] t80083 = true := by
  dsimp only [t80083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118644_ok,t118645_ok,t118646_ok,t118647_ok]
  decide +kernel
def t80082 : CertTree := (.conflictDup 5 7 7 9)
theorem t80082_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,9,6,5,8] [] [] t80082 = true := by
  decide +kernel
def t80081 : CertTree := (.conflictDup 4 6 7 9)
theorem t80081_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,0,6,5,8] [] [] t80081 = true := by
  decide +kernel
def t80080 : CertTree := (.conflictDup 0 3 8 10)
theorem t80080_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,0,6,5,8] [] [] t80080 = true := by
  decide +kernel
def t80079 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80079_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,0,6,5,8] [9] [] t80079 = true := by
  decide +kernel
def t80078 : CertTree := (.advance 4 6 t118643)
theorem t80078_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,6,5,9] [] [] t80078 = true := by
  dsimp only [t80078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118643_ok]
  decide +kernel
def t80077 : CertTree := (.conflictDup 5 7 7 9)
theorem t80077_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,9,6,5,0] [] [] t80077 = true := by
  decide +kernel
def t80076 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t80076_ok : checkTreeNode 11 72 10 [1,3,9,7,8,2,0,6,5,0] [] [] t80076 = true := by
  decide +kernel
def t80075 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t80075_ok : checkTreeNode 11 72 10 [1,3,0,7,8,2,0,6,5,0] [9] [] t80075 = true := by
  decide +kernel
def t80074 : CertTree := (.dual 10001 [(909,p 0x44f24418820c2),(455,p 0x3cd24418820c2),(454,p 0x3c924318818c2)] [])
theorem t80074_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,9,5,7] [] [] t80074 = true := by
  decide +kernel
def t80073 : CertTree := (.branch false t118639 [(2,t118640),(3,t118641),(7,t118642)])
theorem t80073_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,6,0,5,7] [] [] t80073 = true := by
  dsimp only [t80073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118639_ok,t118640_ok,t118641_ok,t118642_ok]
  decide +kernel
def t80072 : CertTree := (.branch false t118635 [(2,t118636),(4,t118637),(7,t118638)])
theorem t80072_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,6,0,5,7] [] [] t80072 = true := by
  dsimp only [t80072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118635_ok,t118636_ok,t118637_ok,t118638_ok]
  decide +kernel
def t80071 : CertTree := (.conflictDup 1 3 8 10)
theorem t80071_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,6,0,5,7] [] [] t80071 = true := by
  decide +kernel
def t80070 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t80070_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,0,5,7] [9] [] t80070 = true := by
  decide +kernel
def t80069 : CertTree := (.branch false t118631 [(2,t118632),(3,t118633),(6,t118634)])
theorem t80069_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,9,5,7] [] [] t80069 = true := by
  dsimp only [t80069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118631_ok,t118632_ok,t118633_ok,t118634_ok]
  decide +kernel
def t80068 : CertTree := (.branch false t118627 [(2,t118628),(3,t118629),(7,t118630)])
theorem t80068_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,0,5,7] [] [] t80068 = true := by
  dsimp only [t80068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118627_ok,t118628_ok,t118629_ok,t118630_ok]
  decide +kernel
def t80067 : CertTree := (.branch false t118623 [(2,t118624),(6,t118625),(7,t118626)])
theorem t80067_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,0,5,7] [] [] t80067 = true := by
  dsimp only [t80067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118623_ok,t118624_ok,t118625_ok,t118626_ok]
  decide +kernel
def t80066 : CertTree := (.conflictDup 1 3 8 10)
theorem t80066_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,0,5,7] [] [] t80066 = true := by
  decide +kernel
def t80065 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80065_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,0,5,7] [9] [] t80065 = true := by
  decide +kernel
def t80064 : CertTree := (.branch false t118619 [(2,t118620),(3,t118621),(6,t118622)])
theorem t80064_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,7,5,9] [] [] t80064 = true := by
  dsimp only [t80064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118619_ok,t118620_ok,t118621_ok,t118622_ok]
  decide +kernel
def t80063 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t80063_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,7,5,0] [] [] t80063 = true := by
  decide +kernel
def t80062 : CertTree := (.dual 9996 [(333,p 0xa94a48a520a94730a39449c834618830c2),(500,p 0xa94a48a520992730939439c834618830c2)] [])
theorem t80062_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,7,5,0] [] [] t80062 = true := by
  decide +kernel
def t80061 : CertTree := (.conflictDup 1 3 7 9)
theorem t80061_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,7,5,0] [] [] t80061 = true := by
  decide +kernel
def t80060 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t80060_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,7,5,0] [9] [] t80060 = true := by
  decide +kernel
def t80059 : CertTree := (.branch false t118616 [(2,t118617),(4,t118618)])
theorem t80059_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,8,5,7] [] [] t80059 = true := by
  dsimp only [t80059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118616_ok,t118617_ok,t118618_ok]
  decide +kernel
def t80058 : CertTree := (.branch false t118613 [(2,t118614),(6,t118615)])
theorem t80058_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,8,5,7] [] [] t80058 = true := by
  dsimp only [t80058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118613_ok,t118614_ok,t118615_ok]
  decide +kernel
def t80057 : CertTree := (.conflictDup 1 3 8 10)
theorem t80057_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,8,5,7] [] [] t80057 = true := by
  decide +kernel
def t80056 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80056_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,8,5,7] [9] [] t80056 = true := by
  decide +kernel
def t80055 : CertTree := (.advance 5 7 t118612)
theorem t80055_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,9,5,7] [] [] t80055 = true := by
  dsimp only [t80055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118612_ok]
  decide +kernel
def t80054 : CertTree := (.advance 5 7 t118611)
theorem t80054_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,8,0,5,7] [] [] t80054 = true := by
  dsimp only [t80054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118611_ok]
  decide +kernel
def t80053 : CertTree := (.conflictDup 1 3 8 10)
theorem t80053_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,8,0,5,7] [] [] t80053 = true := by
  decide +kernel
def t80052 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t80052_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,8,0,5,7] [9] [] t80052 = true := by
  decide +kernel
def t80051 : CertTree := (.conflictDup 3 5 7 9)
theorem t80051_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,9,5,7] [] [] t80051 = true := by
  decide +kernel
def t80050 : CertTree := (.advance 4 6 t118610)
theorem t80050_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,9,0,5,7] [] [] t80050 = true := by
  dsimp only [t80050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118610_ok]
  decide +kernel
def t80049 : CertTree := (.conflictDup 1 3 8 10)
theorem t80049_ok : checkTreeNode 11 72 10 [1,3,9,6,8,2,0,0,5,7] [] [] t80049 = true := by
  decide +kernel
def t80048 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t80048_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,0,5,7] [9] [] t80048 = true := by
  decide +kernel
def t80047 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t80047_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,9,7,5,8] [] [] t80047 = true := by
  decide +kernel
def t80046 : CertTree := (.branch false t118607 [(2,t118608),(6,t118609)])
theorem t80046_ok : checkTreeNode 11 72 10 [1,3,0,6,9,2,0,7,5,8] [] [] t80046 = true := by
  dsimp only [t80046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118607_ok,t118608_ok,t118609_ok]
  decide +kernel
def t80045 : CertTree := (.conflictDup 0 3 8 10)
theorem t80045_ok : checkTreeNode 11 72 10 [1,3,9,6,0,2,0,7,5,8] [] [] t80045 = true := by
  decide +kernel
def t80044 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t80044_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,0,7,5,8] [9] [] t80044 = true := by
  decide +kernel
def t80043 : CertTree := (.conflictDup 3 5 8 10)
theorem t80043_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,7,5,9] [] [] t80043 = true := by
  decide +kernel
def t80042 : CertTree := (.conflictDup 3 6 6 8)
theorem t80042_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,9,7,5,0] [] [] t80042 = true := by
  decide +kernel
def t80041 : CertTree := (.conflictDup 1 3 7 9)
theorem t80041_ok : checkTreeNode 11 72 10 [1,3,9,6,8,2,0,7,5,0] [] [] t80041 = true := by
  decide +kernel
def t80040 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t80040_ok : checkTreeNode 11 72 10 [1,3,0,6,8,2,0,7,5,0] [9] [] t80040 = true := by
  decide +kernel
def t80039 : CertTree := (.branch false t118603 [(2,t118604),(4,t118605),(7,t118606)])
theorem t80039_ok : checkTreeNode 11 72 10 [1,3,0,6,0,2,7,0,5,8] [] [] t80039 = true := by
  dsimp only [t80039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118603_ok,t118604_ok,t118605_ok,t118606_ok]
  decide +kernel
def t46469 : CertTree := (.dual 10002 [(667,p 0x3cd24418820c2),(2000,p 0x3491c318818c2),(2666,p 0x162108)] [])
theorem t46469_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,8,6,5,7] [] [] t46469 = true := by
  decide +kernel
def t46468 : CertTree := (.branch false t80088 [(2,t80089),(3,t80090),(6,t80091)])
theorem t46468_ok : checkTreeNode 11 72 9 [1,3,0,0,8,2,0,6,5,7] [] [] t46468 = true := by
  dsimp only [t46468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80088_ok,t80089_ok,t80090_ok,t80091_ok]
  decide +kernel
def t46467 : CertTree := (.branch false t80084 [(2,t80085),(4,t80086),(6,t80087)])
theorem t46467_ok : checkTreeNode 11 72 9 [1,3,0,8,0,2,0,6,5,7] [] [] t46467 = true := by
  dsimp only [t46467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80084_ok,t80085_ok,t80086_ok,t80087_ok]
  decide +kernel
def t46466 : CertTree := (.conflictDup 0 3 8 10)
theorem t46466_ok : checkTreeNode 11 72 9 [1,3,8,0,0,2,0,6,5,7] [] [] t46466 = true := by
  decide +kernel
def t46465 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46465_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,0,6,5,7] [8] [] t46465 = true := by
  decide +kernel
def t46464 : CertTree := (.advance 4 6 t80083)
theorem t46464_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,6,5,8] [] [] t46464 = true := by
  dsimp only [t46464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80083_ok]
  decide +kernel
def t46463 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t46463_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,8,6,5,0] [] [] t46463 = true := by
  decide +kernel
def t46462 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t46462_ok : checkTreeNode 11 72 9 [1,3,0,8,7,2,0,6,5,0] [] [] t46462 = true := by
  decide +kernel
def t46461 : CertTree := (.conflictDup 1 3 7 9)
theorem t46461_ok : checkTreeNode 11 72 9 [1,3,8,0,7,2,0,6,5,0] [] [] t46461 = true := by
  decide +kernel
def t46460 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t46460_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,0,6,5,0] [8] [] t46460 = true := by
  decide +kernel
def t46459 : CertTree := (.branch false t80079 [(2,t80080),(4,t80081),(6,t80082)])
theorem t46459_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,6,5,8] [] [] t46459 = true := by
  dsimp only [t46459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80079_ok,t80080_ok,t80081_ok,t80082_ok]
  decide +kernel
def t46458 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46458_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,8,6,5,0] [] [] t46458 = true := by
  decide +kernel
def t46457 : CertTree := (.branch false t80075 [(2,t80076),(6,t80077),(9,t80078)])
theorem t46457_ok : checkTreeNode 11 72 9 [1,3,0,7,8,2,0,6,5,0] [] [] t46457 = true := by
  dsimp only [t46457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80075_ok,t80076_ok,t80077_ok,t80078_ok]
  decide +kernel
def t46456 : CertTree := (.conflictDup 1 3 7 9)
theorem t46456_ok : checkTreeNode 11 72 9 [1,3,8,7,0,2,0,6,5,0] [] [] t46456 = true := by
  decide +kernel
def t46455 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46455_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,0,6,5,0] [8] [] t46455 = true := by
  decide +kernel
def t46454 : CertTree := (.branch false t80070 [(2,t80071),(3,t80072),(4,t80073),(7,t80074)])
theorem t46454_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,6,0,5,7] [] [] t46454 = true := by
  dsimp only [t46454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80070_ok,t80071_ok,t80072_ok,t80073_ok,t80074_ok]
  decide +kernel
def t46453 : CertTree := (.branch false t80065 [(2,t80066),(3,t80067),(6,t80068),(7,t80069)])
theorem t46453_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,0,5,7] [] [] t46453 = true := by
  dsimp only [t46453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80065_ok,t80066_ok,t80067_ok,t80068_ok,t80069_ok]
  decide +kernel
def t46452 : CertTree := (.branch false t80060 [(2,t80061),(3,t80062),(6,t80063),(9,t80064)])
theorem t46452_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,7,5,0] [] [] t46452 = true := by
  dsimp only [t46452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80060_ok,t80061_ok,t80062_ok,t80063_ok,t80064_ok]
  decide +kernel
def t46451 : CertTree := (.branch false t80056 [(2,t80057),(4,t80058),(6,t80059)])
theorem t46451_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,8,5,7] [] [] t46451 = true := by
  dsimp only [t46451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80056_ok,t80057_ok,t80058_ok,t80059_ok]
  decide +kernel
def t46450 : CertTree := (.branch false t80052 [(2,t80053),(4,t80054),(7,t80055)])
theorem t46450_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,0,5,7] [] [] t46450 = true := by
  dsimp only [t46450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80052_ok,t80053_ok,t80054_ok,t80055_ok]
  decide +kernel
def t46449 : CertTree := (.branch false t80048 [(2,t80049),(6,t80050),(7,t80051)])
theorem t46449_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,0,5,7] [] [] t46449 = true := by
  dsimp only [t46449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80048_ok,t80049_ok,t80050_ok,t80051_ok]
  decide +kernel
def t46448 : CertTree := (.conflictDup 0 3 8 10)
theorem t46448_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,0,5,7] [] [] t46448 = true := by
  decide +kernel
def t46447 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46447_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,0,5,7] [8] [] t46447 = true := by
  decide +kernel
def t46446 : CertTree := (.branch false t80044 [(2,t80045),(4,t80046),(6,t80047)])
theorem t46446_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,7,5,8] [] [] t46446 = true := by
  dsimp only [t46446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80044_ok,t80045_ok,t80046_ok,t80047_ok]
  decide +kernel
def t46445 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46445_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,8,7,5,0] [] [] t46445 = true := by
  decide +kernel
def t46444 : CertTree := (.branch false t80040 [(2,t80041),(6,t80042),(9,t80043)])
theorem t46444_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,0,7,5,0] [] [] t46444 = true := by
  dsimp only [t46444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80040_ok,t80041_ok,t80042_ok,t80043_ok]
  decide +kernel
def t46443 : CertTree := (.conflictDup 0 3 7 9)
theorem t46443_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,0,7,5,0] [] [] t46443 = true := by
  decide +kernel
def t46442 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46442_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,0,7,5,0] [8] [] t46442 = true := by
  decide +kernel
def t46441 : CertTree := (.advance 5 7 t80039)
theorem t46441_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,0,5,8] [] [] t46441 = true := by
  dsimp only [t46441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80039_ok]
  decide +kernel
def t46440 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46440_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,8,5,0] [] [] t46440 = true := by
  decide +kernel
def t46439 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t46439_ok : checkTreeNode 11 72 9 [1,3,0,6,8,2,7,0,5,0] [] [] t46439 = true := by
  decide +kernel
def t46438 : CertTree := (.dual 10002 [(1429,p 0x152949264a0e25061e3148),(1428,p 0xa94a488420314a)] [])
theorem t46438_ok : checkTreeNode 11 72 9 [1,3,8,6,0,2,7,0,5,0] [] [] t46438 = true := by
  decide +kernel
def t46437 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46437_ok : checkTreeNode 11 72 9 [1,3,0,6,0,2,7,0,5,0] [8] [] t46437 = true := by
  decide +kernel
def t46436 : CertTree := (.conflictDup 3 5 8 10)
theorem t46436_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,0,5,8] [] [] t46436 = true := by
  decide +kernel
def t46435 : CertTree := (.conflictDup 3 5 7 9)
theorem t46435_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,8,5,0] [] [] t46435 = true := by
  decide +kernel
def t46434 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t46434_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,8,0,5,0] [] [] t46434 = true := by
  decide +kernel
def t46433 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t46433_ok : checkTreeNode 11 72 9 [1,3,8,6,7,2,0,0,5,0] [] [] t46433 = true := by
  decide +kernel
def t46432 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t46432_ok : checkTreeNode 11 72 9 [1,3,0,6,7,2,0,0,5,0] [8] [] t46432 = true := by
  decide +kernel
def t23099 : CertTree := (.branch false t46465 [(2,t46466),(3,t46467),(4,t46468),(6,t46469)])
theorem t23099_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,6,5,7] [] [] t23099 = true := by
  dsimp only [t23099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46465_ok,t46466_ok,t46467_ok,t46468_ok,t46469_ok]
  decide +kernel
def t23098 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t23098_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,7,6,5,0] [] [] t23098 = true := by
  decide +kernel
def t23097 : CertTree := (.branch false t46460 [(2,t46461),(3,t46462),(6,t46463),(9,t46464)])
theorem t23097_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,0,6,5,0] [] [] t23097 = true := by
  dsimp only [t23097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46460_ok,t46461_ok,t46462_ok,t46463_ok,t46464_ok]
  decide +kernel
def t23096 : CertTree := (.branch false t46455 [(2,t46456),(4,t46457),(6,t46458),(9,t46459)])
theorem t23096_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,0,6,5,0] [] [] t23096 = true := by
  dsimp only [t23096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46455_ok,t46456_ok,t46457_ok,t46458_ok,t46459_ok]
  decide +kernel
def t23095 : CertTree := (.conflictDup 0 3 7 9)
theorem t23095_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,0,6,5,0] [] [] t23095 = true := by
  decide +kernel
def t23094 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t23094_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,0,6,5,0] [7] [] t23094 = true := by
  decide +kernel
def t23093 : CertTree := (.advance 5 7 t46454)
theorem t23093_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,0,5,7] [] [] t23093 = true := by
  dsimp only [t23093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46454_ok]
  decide +kernel
def t23092 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t23092_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,7,5,0] [] [] t23092 = true := by
  decide +kernel
def t23091 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t23091_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,6,0,5,0] [] [] t23091 = true := by
  decide +kernel
def t23090 : CertTree := (.dual 9999 [(115,p 0x1529492a520e29062641483c718838c2),(1034,p 0x1529492a4a0e25061e394824418820c2),(345,p 0x15294926420e21061e314824418820c2),(5632,p 0x5294)] [])
theorem t23090_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,6,0,5,0] [] [] t23090 = true := by
  decide +kernel
def t23089 : CertTree := (.dual 10005 [(233,p 0x1529492a520e29062678e41862083102),(581,p 0x152949264a0e21061e58841842082102),(349,p 0xa94a49321071a2108),(3488,p 0x2a52922108162108)] [])
theorem t23089_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,6,0,5,0] [] [] t23089 = true := by
  decide +kernel
def t23088 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t23088_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,0,5,0] [7] [] t23088 = true := by
  decide +kernel
def t23087 : CertTree := (.advance 4 6 t46453)
theorem t23087_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,0,5,7] [] [] t23087 = true := by
  dsimp only [t23087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46453_ok]
  decide +kernel
def t23086 : CertTree := (.advance 4 6 t46452)
theorem t23086_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,7,5,0] [] [] t23086 = true := by
  dsimp only [t23086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46452_ok]
  decide +kernel
def t23085 : CertTree := (.dual 10006 [(278,p 0x1529492a520e290614829334618830c2),(278,p 0x1529492a520e250612828f34618830c2),(1111,p 0x54a524990838b1c318818c2),(5000,p 0x5294)] [])
theorem t23085_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,7,0,5,0] [] [] t23085 = true := by
  decide +kernel
def t23084 : CertTree := (.dual 9999 [(714,p 0x1529492aa94730939441c834618830c2),(119,p 0x1529492a890730739439c834618830c2),(834,p 0xa5284210),(5238,p 0x5294)] [])
theorem t23084_ok : checkTreeNode 11 72 8 [1,3,0,7,6,2,0,0,5,0] [] [] t23084 = true := by
  decide +kernel
def t23083 : CertTree := (.dual 10003 [(667,p 0x1529492aa92730939478c41862083102),(666,p 0x2a52924c739c2908),(2000,p 0x294a2239ce),(4000,p 0x5294)] [])
theorem t23083_ok : checkTreeNode 11 72 8 [1,3,7,0,6,2,0,0,5,0] [] [] t23083 = true := by
  decide +kernel
def t23082 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t23082_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,0,5,0] [7] [] t23082 = true := by
  decide +kernel
def t23081 : CertTree := (.branch false t46447 [(2,t46448),(4,t46449),(6,t46450),(7,t46451)])
theorem t23081_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,0,5,7] [] [] t23081 = true := by
  dsimp only [t23081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46447_ok,t46448_ok,t46449_ok,t46450_ok,t46451_ok]
  decide +kernel
def t23080 : CertTree := (.branch false t46442 [(2,t46443),(4,t46444),(6,t46445),(9,t46446)])
theorem t23080_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,7,5,0] [] [] t23080 = true := by
  dsimp only [t23080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46442_ok,t46443_ok,t46444_ok,t46445_ok,t46446_ok]
  decide +kernel
def t23079 : CertTree := (.branch false t46437 [(2,t46438),(4,t46439),(7,t46440),(9,t46441)])
theorem t23079_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,7,0,5,0] [] [] t23079 = true := by
  dsimp only [t23079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46437_ok,t46438_ok,t46439_ok,t46440_ok,t46441_ok]
  decide +kernel
def t23078 : CertTree := (.branch false t46432 [(2,t46433),(6,t46434),(7,t46435),(9,t46436)])
theorem t23078_ok : checkTreeNode 11 72 8 [1,3,0,6,7,2,0,0,5,0] [] [] t23078 = true := by
  dsimp only [t23078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46432_ok,t46433_ok,t46434_ok,t46435_ok,t46436_ok]
  decide +kernel
def t23077 : CertTree := (.dual 2 [(1,p 0xa94a4933c7398314a)] [])
theorem t23077_ok : checkTreeNode 11 72 8 [1,3,7,6,0,2,0,0,5,0] [] [] t23077 = true := by
  decide +kernel
def t23076 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23076_ok : checkTreeNode 11 72 8 [1,3,0,6,0,2,0,0,5,0] [7] [] t23076 = true := by
  decide +kernel
def t8931 : CertTree := (.branch false t23094 [(2,t23095),(3,t23096),(4,t23097),(6,t23098),(9,t23099)])
theorem t8931_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,0,6,5,0] [] [] t8931 = true := by
  dsimp only [t8931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23094_ok,t23095_ok,t23096_ok,t23097_ok,t23098_ok,t23099_ok]
  decide +kernel
def t8930 : CertTree := (.branch false t23088 [(2,t23089),(3,t23090),(4,t23091),(7,t23092),(9,t23093)])
theorem t8930_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,6,0,5,0] [] [] t8930 = true := by
  dsimp only [t8930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23088_ok,t23089_ok,t23090_ok,t23091_ok,t23092_ok,t23093_ok]
  decide +kernel
def t8929 : CertTree := (.branch false t23082 [(2,t23083),(3,t23084),(6,t23085),(7,t23086),(9,t23087)])
theorem t8929_ok : checkTreeNode 11 72 7 [1,3,0,0,6,2,0,0,5,0] [] [] t8929 = true := by
  dsimp only [t8929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23082_ok,t23083_ok,t23084_ok,t23085_ok,t23086_ok,t23087_ok]
  decide +kernel
def t8928 : CertTree := (.branch false t23076 [(2,t23077),(4,t23078),(6,t23079),(7,t23080),(9,t23081)])
theorem t8928_ok : checkTreeNode 11 72 7 [1,3,0,6,0,2,0,0,5,0] [] [] t8928 = true := by
  dsimp only [t8928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23076_ok,t23077_ok,t23078_ok,t23079_ok,t23080_ok,t23081_ok]
  decide +kernel
end Pure11L72
