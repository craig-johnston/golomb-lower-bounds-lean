import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210772 : CertTree := (.conflictDup 5 8 8 11)
theorem t210772_ok : checkTreeNode 12 85 17 [1,9,0,11,4,8,6,7,16,3,2] [] [] t210772 = true := by
  decide +kernel
def t210771 : CertTree := (.conflictDup 1 3 4 8)
theorem t210771_ok : checkTreeNode 12 85 17 [1,9,16,11,4,8,6,7,0,3,2] [] [] t210771 = true := by
  decide +kernel
def t210770 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210770_ok : checkTreeNode 12 85 17 [1,9,0,11,4,8,6,7,0,3,2] [16] [] t210770 = true := by
  decide +kernel
def t209850 : CertTree := (.conflictDup 0 3 8 11)
theorem t209850_ok : checkTreeNode 12 85 16 [1,10,9,0,4,8,6,7,15,3,2] [] [] t209850 = true := by
  decide +kernel
def t209849 : CertTree := (.conflictDup 1 3 3 5)
theorem t209849_ok : checkTreeNode 12 85 16 [1,10,9,15,4,8,6,7,0,3,2] [] [] t209849 = true := by
  decide +kernel
def t209848 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209848_ok : checkTreeNode 12 85 16 [1,10,9,0,4,8,6,7,0,3,2] [15] [] t209848 = true := by
  decide +kernel
def t209847 : CertTree := (.branch false t210770 [(2,t210771),(8,t210772)])
theorem t209847_ok : checkTreeNode 12 85 16 [1,9,0,11,4,8,6,7,0,3,2] [] [] t209847 = true := by
  dsimp only [t209847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210770_ok,t210771_ok,t210772_ok]
  decide +kernel
def t206671 : CertTree := (.conflictDup 2 4 7 10)
theorem t206671_ok : checkTreeNode 12 85 15 [1,8,11,13,4,0,6,14,7,3,2] [] [] t206671 = true := by
  decide +kernel
def t206670 : CertTree := (.conflictDup 0 3 5 7)
theorem t206670_ok : checkTreeNode 12 85 15 [1,8,11,13,4,14,6,0,7,3,2] [] [] t206670 = true := by
  decide +kernel
def t206669 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206669_ok : checkTreeNode 12 85 15 [1,8,11,13,4,0,6,0,7,3,2] [14] [] t206669 = true := by
  decide +kernel
def t206668 : CertTree := (.branch false t209848 [(3,t209849),(8,t209850)])
theorem t206668_ok : checkTreeNode 12 85 15 [1,10,9,0,4,8,6,7,0,3,2] [] [] t206668 = true := by
  dsimp only [t206668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209848_ok,t209849_ok,t209850_ok]
  decide +kernel
def t206667 : CertTree := (.advance 3 5 t209847)
theorem t206667_ok : checkTreeNode 12 85 15 [1,9,0,11,4,8,6,7,0,3,2] [] [] t206667 = true := by
  dsimp only [t206667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209847_ok]
  decide +kernel
def t206666 : CertTree := (.conflictDup 5 7 8 10)
theorem t206666_ok : checkTreeNode 12 85 15 [1,9,0,8,4,11,6,7,14,3,2] [] [] t206666 = true := by
  decide +kernel
def t206665 : CertTree := (.conflictDup 0 3 5 8)
theorem t206665_ok : checkTreeNode 12 85 15 [1,9,14,8,4,11,6,7,0,3,2] [] [] t206665 = true := by
  decide +kernel
def t206664 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206664_ok : checkTreeNode 12 85 15 [1,9,0,8,4,11,6,7,0,3,2] [14] [] t206664 = true := by
  decide +kernel
def t206663 : CertTree := (.conflictDup 2 4 8 11)
theorem t206663_ok : checkTreeNode 12 85 15 [1,9,11,8,4,0,6,7,14,3,2] [] [] t206663 = true := by
  decide +kernel
def t206662 : CertTree := (.conflictDup 1 3 5 7)
theorem t206662_ok : checkTreeNode 12 85 15 [1,9,11,8,4,14,6,7,0,3,2] [] [] t206662 = true := by
  decide +kernel
def t206661 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206661_ok : checkTreeNode 12 85 15 [1,9,11,8,4,0,6,7,0,3,2] [14] [] t206661 = true := by
  decide +kernel
def t206660 : CertTree := (.conflictDup 0 3 8 11)
theorem t206660_ok : checkTreeNode 12 85 15 [1,8,10,12,4,11,6,7,14,3,2] [] [] t206660 = true := by
  decide +kernel
def t206659 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206659_ok : checkTreeNode 12 85 15 [1,8,10,12,4,11,6,7,0,3,2] [14] [] t206659 = true := by
  decide +kernel
def t197561 : CertTree := (.conflictDup 0 3 7 9)
theorem t197561_ok : checkTreeNode 12 85 14 [1,8,11,0,4,0,6,13,7,3,2] [] [] t197561 = true := by
  decide +kernel
def t197560 : CertTree := (.conflictDup 1 3 5 7)
theorem t197560_ok : checkTreeNode 12 85 14 [1,8,11,0,4,13,6,0,7,3,2] [] [] t197560 = true := by
  decide +kernel
def t197559 : CertTree := (.branch false t206669 [(5,t206670),(7,t206671)])
theorem t197559_ok : checkTreeNode 12 85 14 [1,8,11,13,4,0,6,0,7,3,2] [] [] t197559 = true := by
  dsimp only [t197559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206669_ok,t206670_ok,t206671_ok]
  decide +kernel
def t197558 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t197558_ok : checkTreeNode 12 85 14 [1,8,11,0,4,0,6,0,7,3,2] [13] [] t197558 = true := by
  decide +kernel
def t197557 : CertTree := (.advance 5 7 t206668)
theorem t197557_ok : checkTreeNode 12 85 14 [1,10,9,0,4,8,6,7,0,3,2] [] [] t197557 = true := by
  dsimp only [t197557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206668_ok]
  decide +kernel
def t197556 : CertTree := (.advance 5 7 t206667)
theorem t197556_ok : checkTreeNode 12 85 14 [1,9,0,11,4,8,6,7,0,3,2] [] [] t197556 = true := by
  dsimp only [t197556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206667_ok]
  decide +kernel
def t197555 : CertTree := (.branch false t206664 [(2,t206665),(8,t206666)])
theorem t197555_ok : checkTreeNode 12 85 14 [1,9,0,8,4,11,6,7,0,3,2] [] [] t197555 = true := by
  dsimp only [t197555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206664_ok,t206665_ok,t206666_ok]
  decide +kernel
def t197554 : CertTree := (.branch false t206661 [(5,t206662),(8,t206663)])
theorem t197554_ok : checkTreeNode 12 85 14 [1,9,11,8,4,0,6,7,0,3,2] [] [] t197554 = true := by
  dsimp only [t197554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206661_ok,t206662_ok,t206663_ok]
  decide +kernel
def t197553 : CertTree := (.branch false t206659 [(8,t206660)])
theorem t197553_ok : checkTreeNode 12 85 14 [1,8,10,12,4,11,6,7,0,3,2] [] [] t197553 = true := by
  dsimp only [t197553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206659_ok,t206660_ok]
  decide +kernel
def t177970 : CertTree := (.conflictDup 0 3 8 11)
theorem t177970_ok : checkTreeNode 12 85 13 [1,9,7,0,4,11,8,6,12,3,2] [] [] t177970 = true := by
  decide +kernel
def t177969 : CertTree := (.conflictDup 2 4 5 7)
theorem t177969_ok : checkTreeNode 12 85 13 [1,9,7,12,4,11,8,6,0,3,2] [] [] t177969 = true := by
  decide +kernel
def t177968 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177968_ok : checkTreeNode 12 85 13 [1,9,7,0,4,11,8,6,0,3,2] [12] [] t177968 = true := by
  decide +kernel
def t177967 : CertTree := (.conflictDup 0 3 8 11)
theorem t177967_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,8,6,12,3,2] [] [] t177967 = true := by
  decide +kernel
def t177966 : CertTree := (.conflictDup 1 3 4 6)
theorem t177966_ok : checkTreeNode 12 85 13 [1,9,7,11,4,12,8,6,0,3,2] [] [] t177966 = true := by
  decide +kernel
def t177965 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177965_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,8,6,0,3,2] [12] [] t177965 = true := by
  decide +kernel
def t177964 : CertTree := (.conflictDup 6 8 8 11)
theorem t177964_ok : checkTreeNode 12 85 13 [1,8,7,0,4,10,11,6,12,3,2] [] [] t177964 = true := by
  decide +kernel
def t177963 : CertTree := (.conflictDup 1 4 5 8)
theorem t177963_ok : checkTreeNode 12 85 13 [1,8,7,12,4,10,11,6,0,3,2] [] [] t177963 = true := by
  decide +kernel
def t177962 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177962_ok : checkTreeNode 12 85 13 [1,8,7,0,4,10,11,6,0,3,2] [12] [] t177962 = true := by
  decide +kernel
def t177961 : CertTree := (.conflictDup 6 8 8 10)
theorem t177961_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,9,6,12,3,2] [] [] t177961 = true := by
  decide +kernel
def t177960 : CertTree := (.conflictDup 2 4 5 7)
theorem t177960_ok : checkTreeNode 12 85 13 [1,7,11,10,4,12,9,6,0,3,2] [] [] t177960 = true := by
  decide +kernel
def t177959 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177959_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,9,6,0,3,2] [12] [] t177959 = true := by
  decide +kernel
def t177958 : CertTree := (.conflictDup 3 5 8 10)
theorem t177958_ok : checkTreeNode 12 85 13 [1,7,0,11,4,9,10,6,12,3,2] [] [] t177958 = true := by
  decide +kernel
def t177957 : CertTree := (.conflictDup 1 3 5 7)
theorem t177957_ok : checkTreeNode 12 85 13 [1,7,12,11,4,9,10,6,0,3,2] [] [] t177957 = true := by
  decide +kernel
def t177956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177956_ok : checkTreeNode 12 85 13 [1,7,0,11,4,9,10,6,0,3,2] [12] [] t177956 = true := by
  decide +kernel
def t177955 : CertTree := (.conflictDup 6 8 8 11)
theorem t177955_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,11,6,12,3,2] [] [] t177955 = true := by
  decide +kernel
def t177954 : CertTree := (.conflictDup 2 5 5 8)
theorem t177954_ok : checkTreeNode 12 85 13 [1,7,12,10,4,9,11,6,0,3,2] [] [] t177954 = true := by
  decide +kernel
def t177953 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177953_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,11,6,0,3,2] [12] [] t177953 = true := by
  decide +kernel
def t177952 : CertTree := (.conflictDup 3 6 7 11)
theorem t177952_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,0,6,12,3,2] [] [] t177952 = true := by
  decide +kernel
def t177951 : CertTree := (.conflictDup 1 3 6 8)
theorem t177951_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,12,6,0,3,2] [] [] t177951 = true := by
  decide +kernel
def t177950 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177950_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,0,6,0,3,2] [12] [] t177950 = true := by
  decide +kernel
def t177949 : CertTree := (.conflictDup 1 3 8 11)
theorem t177949_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,0,6,12,3,2] [] [] t177949 = true := by
  decide +kernel
def t177948 : CertTree := (.conflictDup 0 3 6 8)
theorem t177948_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,12,6,0,3,2] [] [] t177948 = true := by
  decide +kernel
def t177947 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177947_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,0,6,0,3,2] [12] [] t177947 = true := by
  decide +kernel
def t177946 : CertTree := (.conflictDup 4 6 8 10)
theorem t177946_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,10,6,12,3,2] [] [] t177946 = true := by
  decide +kernel
def t177945 : CertTree := (.conflictDup 2 4 5 7)
theorem t177945_ok : checkTreeNode 12 85 13 [1,7,12,9,4,11,10,6,0,3,2] [] [] t177945 = true := by
  decide +kernel
def t177944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177944_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,10,6,0,3,2] [12] [] t177944 = true := by
  decide +kernel
def t177943 : CertTree := (.conflictDup 1 3 7 9)
theorem t177943_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,10,6,12,3,2] [] [] t177943 = true := by
  decide +kernel
def t177942 : CertTree := (.conflictDup 4 6 6 8)
theorem t177942_ok : checkTreeNode 12 85 13 [1,7,11,9,4,12,10,6,0,3,2] [] [] t177942 = true := by
  decide +kernel
def t177941 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177941_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,10,6,0,3,2] [12] [] t177941 = true := by
  decide +kernel
def t177940 : CertTree := (.conflictDup 6 8 8 11)
theorem t177940_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,11,6,12,3,2] [] [] t177940 = true := by
  decide +kernel
def t177939 : CertTree := (.conflictDup 2 4 5 7)
theorem t177939_ok : checkTreeNode 12 85 13 [1,7,12,9,4,10,11,6,0,3,2] [] [] t177939 = true := by
  decide +kernel
def t177938 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177938_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,11,6,0,3,2] [12] [] t177938 = true := by
  decide +kernel
def t177937 : CertTree := (.conflictDup 3 6 7 11)
theorem t177937_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,0,6,12,3,2] [] [] t177937 = true := by
  decide +kernel
def t177936 : CertTree := (.conflictDup 1 3 6 8)
theorem t177936_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,12,6,0,3,2] [] [] t177936 = true := by
  decide +kernel
def t177935 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177935_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,0,6,0,3,2] [12] [] t177935 = true := by
  decide +kernel
def t177934 : CertTree := (.conflictDup 1 3 8 11)
theorem t177934_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,0,6,12,3,2] [] [] t177934 = true := by
  decide +kernel
def t177933 : CertTree := (.conflictDup 0 3 6 8)
theorem t177933_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,12,6,0,3,2] [] [] t177933 = true := by
  decide +kernel
def t177932 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177932_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,0,6,0,3,2] [12] [] t177932 = true := by
  decide +kernel
def t177931 : CertTree := (.conflictDup 0 3 8 11)
theorem t177931_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,0,6,12,3,2] [] [] t177931 = true := by
  decide +kernel
def t177930 : CertTree := (.conflictDup 0 4 5 8)
theorem t177930_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,12,6,0,3,2] [] [] t177930 = true := by
  decide +kernel
def t177929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177929_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,0,6,0,3,2] [12] [] t177929 = true := by
  decide +kernel
def t177928 : CertTree := (.conflictDup 0 3 8 11)
theorem t177928_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,0,6,12,3,2] [] [] t177928 = true := by
  decide +kernel
def t177927 : CertTree := (.conflictDup 2 5 5 7)
theorem t177927_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,12,6,0,3,2] [] [] t177927 = true := by
  decide +kernel
def t177926 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177926_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,0,6,0,3,2] [12] [] t177926 = true := by
  decide +kernel
def t177925 : CertTree := (.branch false t197558 [(3,t197559),(5,t197560),(7,t197561)])
theorem t177925_ok : checkTreeNode 12 85 13 [1,8,11,0,4,0,6,0,7,3,2] [] [] t177925 = true := by
  dsimp only [t177925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197558_ok,t197559_ok,t197560_ok,t197561_ok]
  decide +kernel
def t177924 : CertTree := (.advance 6 8 t197557)
theorem t177924_ok : checkTreeNode 12 85 13 [1,10,9,0,4,8,6,7,0,3,2] [] [] t177924 = true := by
  dsimp only [t177924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197557_ok]
  decide +kernel
def t177923 : CertTree := (.advance 6 8 t197556)
theorem t177923_ok : checkTreeNode 12 85 13 [1,9,0,11,4,8,6,7,0,3,2] [] [] t177923 = true := by
  dsimp only [t177923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197556_ok]
  decide +kernel
def t177922 : CertTree := (.advance 6 8 t197555)
theorem t177922_ok : checkTreeNode 12 85 13 [1,9,0,8,4,11,6,7,0,3,2] [] [] t177922 = true := by
  dsimp only [t177922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197555_ok]
  decide +kernel
def t177921 : CertTree := (.advance 6 8 t197554)
theorem t177921_ok : checkTreeNode 12 85 13 [1,9,11,8,4,0,6,7,0,3,2] [] [] t177921 = true := by
  dsimp only [t177921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197554_ok]
  decide +kernel
def t177920 : CertTree := (.conflictDup 1 3 8 11)
theorem t177920_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,6,7,12,3,2] [] [] t177920 = true := by
  decide +kernel
def t177919 : CertTree := (.conflictDup 0 3 5 7)
theorem t177919_ok : checkTreeNode 12 85 13 [1,9,8,11,4,12,6,7,0,3,2] [] [] t177919 = true := by
  decide +kernel
def t177918 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177918_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,6,7,0,3,2] [12] [] t177918 = true := by
  decide +kernel
def t177917 : CertTree := (.conflictDup 3 5 8 10)
theorem t177917_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,6,7,12,3,2] [] [] t177917 = true := by
  decide +kernel
def t177916 : CertTree := (.conflictDup 2 4 5 8)
theorem t177916_ok : checkTreeNode 12 85 13 [1,8,12,11,4,10,6,7,0,3,2] [] [] t177916 = true := by
  decide +kernel
def t177915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177915_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,6,7,0,3,2] [12] [] t177915 = true := by
  decide +kernel
def t177914 : CertTree := (.conflictDup 5 7 8 11)
theorem t177914_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,6,7,12,3,2] [] [] t177914 = true := by
  decide +kernel
def t177913 : CertTree := (.conflictDup 0 3 4 7)
theorem t177913_ok : checkTreeNode 12 85 13 [1,8,12,10,4,11,6,7,0,3,2] [] [] t177913 = true := by
  decide +kernel
def t177912 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177912_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,6,7,0,3,2] [12] [] t177912 = true := by
  decide +kernel
def t177911 : CertTree := (.conflictDup 1 3 7 9)
theorem t177911_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,6,7,12,3,2] [] [] t177911 = true := by
  decide +kernel
def t177910 : CertTree := (.conflictDup 2 5 5 8)
theorem t177910_ok : checkTreeNode 12 85 13 [1,8,11,10,4,12,6,7,0,3,2] [] [] t177910 = true := by
  decide +kernel
def t177909 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177909_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,6,7,0,3,2] [12] [] t177909 = true := by
  decide +kernel
def t177908 : CertTree := (.conflictDup 5 7 8 11)
theorem t177908_ok : checkTreeNode 12 85 13 [1,8,10,0,4,11,6,7,12,3,2] [] [] t177908 = true := by
  decide +kernel
def t177907 : CertTree := (.advance 6 8 t197553)
theorem t177907_ok : checkTreeNode 12 85 13 [1,8,10,12,4,11,6,7,0,3,2] [] [] t177907 = true := by
  dsimp only [t177907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197553_ok]
  decide +kernel
def t177906 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177906_ok : checkTreeNode 12 85 13 [1,8,10,0,4,11,6,7,0,3,2] [12] [] t177906 = true := by
  decide +kernel
def t177905 : CertTree := (.conflictDup 3 5 8 10)
theorem t177905_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,6,7,12,3,2] [] [] t177905 = true := by
  decide +kernel
def t177904 : CertTree := (.conflictDup 2 5 5 8)
theorem t177904_ok : checkTreeNode 12 85 13 [1,8,10,11,4,12,6,7,0,3,2] [] [] t177904 = true := by
  decide +kernel
def t177903 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177903_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,6,7,0,3,2] [12] [] t177903 = true := by
  decide +kernel
def t145122 : CertTree := (.conflictDup 1 3 8 11)
theorem t145122_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,8,6,11,3,2] [] [] t145122 = true := by
  decide +kernel
def t145121 : CertTree := (.branch false t177968 [(3,t177969),(8,t177970)])
theorem t145121_ok : checkTreeNode 12 85 12 [1,9,7,0,4,11,8,6,0,3,2] [] [] t145121 = true := by
  dsimp only [t145121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177968_ok,t177969_ok,t177970_ok]
  decide +kernel
def t145120 : CertTree := (.branch false t177965 [(5,t177966),(8,t177967)])
theorem t145120_ok : checkTreeNode 12 85 12 [1,9,7,11,4,0,8,6,0,3,2] [] [] t145120 = true := by
  dsimp only [t145120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177965_ok,t177966_ok,t177967_ok]
  decide +kernel
def t145119 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145119_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,8,6,0,3,2] [11] [] t145119 = true := by
  decide +kernel
def t145118 : CertTree := (.conflictDup 1 3 8 11)
theorem t145118_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,0,6,11,3,2] [] [] t145118 = true := by
  decide +kernel
def t145117 : CertTree := (.conflictDup 0 3 6 8)
theorem t145117_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,11,6,0,3,2] [] [] t145117 = true := by
  decide +kernel
def t145116 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t145116_ok : checkTreeNode 12 85 12 [1,9,7,11,4,8,0,6,0,3,2] [] [] t145116 = true := by
  decide +kernel
def t145115 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145115_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,0,6,0,3,2] [11] [] t145115 = true := by
  decide +kernel
def t145114 : CertTree := (.conflictDup 0 3 8 11)
theorem t145114_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,0,6,11,3,2] [] [] t145114 = true := by
  decide +kernel
def t145113 : CertTree := (.branch false t177962 [(3,t177963),(8,t177964)])
theorem t145113_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,11,6,0,3,2] [] [] t145113 = true := by
  dsimp only [t145113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177962_ok,t177963_ok,t177964_ok]
  decide +kernel
def t145112 : CertTree := (.conflictDup 1 3 3 5)
theorem t145112_ok : checkTreeNode 12 85 12 [1,8,7,11,4,10,0,6,0,3,2] [] [] t145112 = true := by
  decide +kernel
def t145111 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145111_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,0,6,0,3,2] [11] [] t145111 = true := by
  decide +kernel
def t145110 : CertTree := (.conflictDup 0 3 8 11)
theorem t145110_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,0,6,11,3,2] [] [] t145110 = true := by
  decide +kernel
def t145109 : CertTree := (.conflictDup 2 4 6 8)
theorem t145109_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,11,6,0,3,2] [] [] t145109 = true := by
  decide +kernel
def t145108 : CertTree := (.conflictDup 1 3 4 6)
theorem t145108_ok : checkTreeNode 12 85 12 [1,8,7,10,4,11,0,6,0,3,2] [] [] t145108 = true := by
  decide +kernel
def t145107 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t145107_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,0,6,0,3,2] [11] [] t145107 = true := by
  decide +kernel
def t145106 : CertTree := (.conflictDup 4 6 8 10)
theorem t145106_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,9,6,11,3,2] [] [] t145106 = true := by
  decide +kernel
def t145105 : CertTree := (.conflictDup 3 5 6 8)
theorem t145105_ok : checkTreeNode 12 85 12 [1,7,0,11,4,10,9,6,0,3,2] [] [] t145105 = true := by
  decide +kernel
def t145104 : CertTree := (.conflictDup 0 3 5 7)
theorem t145104_ok : checkTreeNode 12 85 12 [1,7,11,0,4,10,9,6,0,3,2] [] [] t145104 = true := by
  decide +kernel
def t145103 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145103_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,9,6,0,3,2] [11] [] t145103 = true := by
  decide +kernel
def t145102 : CertTree := (.conflictDup 3 5 8 10)
theorem t145102_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,9,6,11,3,2] [] [] t145102 = true := by
  decide +kernel
def t145101 : CertTree := (.conflictDup 4 6 6 8)
theorem t145101_ok : checkTreeNode 12 85 12 [1,7,0,10,4,11,9,6,0,3,2] [] [] t145101 = true := by
  decide +kernel
def t145100 : CertTree := (.branch false t177959 [(5,t177960),(8,t177961)])
theorem t145100_ok : checkTreeNode 12 85 12 [1,7,11,10,4,0,9,6,0,3,2] [] [] t145100 = true := by
  dsimp only [t145100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177959_ok,t177960_ok,t177961_ok]
  decide +kernel
def t145099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145099_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,9,6,0,3,2] [11] [] t145099 = true := by
  decide +kernel
def t145098 : CertTree := (.conflictDup 1 3 7 9)
theorem t145098_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,9,6,11,3,2] [] [] t145098 = true := by
  decide +kernel
def t145097 : CertTree := (.conflictDup 4 6 6 8)
theorem t145097_ok : checkTreeNode 12 85 12 [1,7,10,0,4,11,9,6,0,3,2] [] [] t145097 = true := by
  decide +kernel
def t145096 : CertTree := (.conflictDup 3 5 6 8)
theorem t145096_ok : checkTreeNode 12 85 12 [1,7,10,11,4,0,9,6,0,3,2] [] [] t145096 = true := by
  decide +kernel
def t145095 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145095_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,9,6,0,3,2] [11] [] t145095 = true := by
  decide +kernel
def t145094 : CertTree := (.conflictDup 6 8 8 11)
theorem t145094_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,10,6,11,3,2] [] [] t145094 = true := by
  decide +kernel
def t145093 : CertTree := (.branch false t177956 [(2,t177957),(8,t177958)])
theorem t145093_ok : checkTreeNode 12 85 12 [1,7,0,11,4,9,10,6,0,3,2] [] [] t145093 = true := by
  dsimp only [t145093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177956_ok,t177957_ok,t177958_ok]
  decide +kernel
def t145092 : CertTree := (.conflictDup 0 3 5 7)
theorem t145092_ok : checkTreeNode 12 85 12 [1,7,11,0,4,9,10,6,0,3,2] [] [] t145092 = true := by
  decide +kernel
def t145091 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145091_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,10,6,0,3,2] [11] [] t145091 = true := by
  decide +kernel
def t145090 : CertTree := (.conflictDup 3 5 8 10)
theorem t145090_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,0,6,11,3,2] [] [] t145090 = true := by
  decide +kernel
def t145089 : CertTree := (.branch false t177953 [(2,t177954),(8,t177955)])
theorem t145089_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,11,6,0,3,2] [] [] t145089 = true := by
  dsimp only [t145089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177953_ok,t177954_ok,t177955_ok]
  decide +kernel
def t145088 : CertTree := (.branch false t177950 [(6,t177951),(8,t177952)])
theorem t145088_ok : checkTreeNode 12 85 12 [1,7,11,10,4,9,0,6,0,3,2] [] [] t145088 = true := by
  dsimp only [t145088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177950_ok,t177951_ok,t177952_ok]
  decide +kernel
def t145087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145087_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,0,6,0,3,2] [11] [] t145087 = true := by
  decide +kernel
def t145086 : CertTree := (.conflictDup 1 3 7 9)
theorem t145086_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,0,6,11,3,2] [] [] t145086 = true := by
  decide +kernel
def t145085 : CertTree := (.conflictDup 1 3 6 8)
theorem t145085_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,11,6,0,3,2] [] [] t145085 = true := by
  decide +kernel
def t145084 : CertTree := (.branch false t177947 [(6,t177948),(8,t177949)])
theorem t145084_ok : checkTreeNode 12 85 12 [1,7,10,11,4,9,0,6,0,3,2] [] [] t145084 = true := by
  dsimp only [t145084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177947_ok,t177948_ok,t177949_ok]
  decide +kernel
def t145083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145083_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,0,6,0,3,2] [11] [] t145083 = true := by
  decide +kernel
def t145082 : CertTree := (.conflictDup 6 8 8 11)
theorem t145082_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,10,6,11,3,2] [] [] t145082 = true := by
  decide +kernel
def t145081 : CertTree := (.branch false t177944 [(2,t177945),(8,t177946)])
theorem t145081_ok : checkTreeNode 12 85 12 [1,7,0,9,4,11,10,6,0,3,2] [] [] t145081 = true := by
  dsimp only [t145081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177944_ok,t177945_ok,t177946_ok]
  decide +kernel
def t145080 : CertTree := (.branch false t177941 [(5,t177942),(8,t177943)])
theorem t145080_ok : checkTreeNode 12 85 12 [1,7,11,9,4,0,10,6,0,3,2] [] [] t145080 = true := by
  dsimp only [t145080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177941_ok,t177942_ok,t177943_ok]
  decide +kernel
def t145079 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145079_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,10,6,0,3,2] [11] [] t145079 = true := by
  decide +kernel
def t145078 : CertTree := (.conflictDup 4 6 8 10)
theorem t145078_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,0,6,11,3,2] [] [] t145078 = true := by
  decide +kernel
def t145077 : CertTree := (.branch false t177938 [(2,t177939),(8,t177940)])
theorem t145077_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,11,6,0,3,2] [] [] t145077 = true := by
  dsimp only [t145077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177938_ok,t177939_ok,t177940_ok]
  decide +kernel
def t145076 : CertTree := (.branch false t177935 [(6,t177936),(8,t177937)])
theorem t145076_ok : checkTreeNode 12 85 12 [1,7,11,9,4,10,0,6,0,3,2] [] [] t145076 = true := by
  dsimp only [t145076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177935_ok,t177936_ok,t177937_ok]
  decide +kernel
def t145075 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145075_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,0,6,0,3,2] [11] [] t145075 = true := by
  decide +kernel
def t145074 : CertTree := (.conflictDup 1 3 7 9)
theorem t145074_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,0,6,11,3,2] [] [] t145074 = true := by
  decide +kernel
def t145073 : CertTree := (.conflictDup 1 3 6 8)
theorem t145073_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,11,6,0,3,2] [] [] t145073 = true := by
  decide +kernel
def t145072 : CertTree := (.branch false t177932 [(6,t177933),(8,t177934)])
theorem t145072_ok : checkTreeNode 12 85 12 [1,7,10,9,4,11,0,6,0,3,2] [] [] t145072 = true := by
  dsimp only [t145072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177932_ok,t177933_ok,t177934_ok]
  decide +kernel
def t145071 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t145071_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,0,6,0,3,2] [11] [] t145071 = true := by
  decide +kernel
def t145070 : CertTree := (.conflictDup 1 3 8 11)
theorem t145070_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,0,6,11,3,2] [] [] t145070 = true := by
  decide +kernel
def t145069 : CertTree := (.conflictDup 0 3 6 8)
theorem t145069_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,11,6,0,3,2] [] [] t145069 = true := by
  decide +kernel
def t145068 : CertTree := (.branch false t177929 [(6,t177930),(8,t177931)])
theorem t145068_ok : checkTreeNode 12 85 12 [1,7,9,11,4,10,0,6,0,3,2] [] [] t145068 = true := by
  dsimp only [t145068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177929_ok,t177930_ok,t177931_ok]
  decide +kernel
def t145067 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145067_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,0,6,0,3,2] [11] [] t145067 = true := by
  decide +kernel
def t145066 : CertTree := (.conflictDup 1 3 8 11)
theorem t145066_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,0,6,11,3,2] [] [] t145066 = true := by
  decide +kernel
def t145065 : CertTree := (.conflictDup 0 3 6 8)
theorem t145065_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,11,6,0,3,2] [] [] t145065 = true := by
  decide +kernel
def t145064 : CertTree := (.branch false t177926 [(6,t177927),(8,t177928)])
theorem t145064_ok : checkTreeNode 12 85 12 [1,7,9,10,4,11,0,6,0,3,2] [] [] t145064 = true := by
  dsimp only [t145064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177926_ok,t177927_ok,t177928_ok]
  decide +kernel
def t145063 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t145063_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,0,6,0,3,2] [11] [] t145063 = true := by
  decide +kernel
def t145062 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t145062_ok : checkTreeNode 12 85 12 [1,0,8,0,4,9,6,11,7,3,2] [] [] t145062 = true := by
  decide +kernel
def t145061 : CertTree := (.conflictDup 3 5 5 7)
theorem t145061_ok : checkTreeNode 12 85 12 [1,0,8,11,4,9,6,0,7,3,2] [] [] t145061 = true := by
  decide +kernel
def t145060 : CertTree := (.conflictDup 0 2 8 11)
theorem t145060_ok : checkTreeNode 12 85 12 [1,11,8,0,4,9,6,0,7,3,2] [] [] t145060 = true := by
  decide +kernel
def t145059 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t145059_ok : checkTreeNode 12 85 12 [1,0,8,0,4,9,6,0,7,3,2] [11] [] t145059 = true := by
  decide +kernel
def t145058 : CertTree := (.conflictDup 2 5 7 10)
theorem t145058_ok : checkTreeNode 12 85 12 [1,0,8,9,4,0,6,11,7,3,2] [] [] t145058 = true := by
  decide +kernel
def t145057 : CertTree := (.conflictDup 2 4 5 7)
theorem t145057_ok : checkTreeNode 12 85 12 [1,0,8,9,4,11,6,0,7,3,2] [] [] t145057 = true := by
  decide +kernel
def t145056 : CertTree := (.conflictDup 0 2 8 11)
theorem t145056_ok : checkTreeNode 12 85 12 [1,11,8,9,4,0,6,0,7,3,2] [] [] t145056 = true := by
  decide +kernel
def t145055 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t145055_ok : checkTreeNode 12 85 12 [1,0,8,9,4,0,6,0,7,3,2] [11] [] t145055 = true := by
  decide +kernel
def t145054 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2),(1,p 0x2108)] [])
theorem t145054_ok : checkTreeNode 12 85 12 [1,8,0,0,4,0,6,11,7,3,2] [] [] t145054 = true := by
  decide +kernel
def t145053 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t145053_ok : checkTreeNode 12 85 12 [1,8,0,0,4,11,6,0,7,3,2] [] [] t145053 = true := by
  decide +kernel
def t145052 : CertTree := (.dual 1 [(1,p 0x10840631818c6)] [])
theorem t145052_ok : checkTreeNode 12 85 12 [1,8,0,11,4,0,6,0,7,3,2] [] [] t145052 = true := by
  decide +kernel
def t145051 : CertTree := (.advance 8 11 t177925)
theorem t145051_ok : checkTreeNode 12 85 12 [1,8,11,0,4,0,6,0,7,3,2] [] [] t145051 = true := by
  dsimp only [t145051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177925_ok]
  decide +kernel
def t145050 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t145050_ok : checkTreeNode 12 85 12 [1,8,0,0,4,0,6,0,7,3,2] [11] [] t145050 = true := by
  decide +kernel
def t145049 : CertTree := (.advance 4 6 t177924)
theorem t145049_ok : checkTreeNode 12 85 12 [1,10,9,0,4,8,6,7,0,3,2] [] [] t145049 = true := by
  dsimp only [t145049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177924_ok]
  decide +kernel
def t145048 : CertTree := (.conflictDup 5 7 8 10)
theorem t145048_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,6,7,11,3,2] [] [] t145048 = true := by
  decide +kernel
def t145047 : CertTree := (.advance 4 6 t177923)
theorem t145047_ok : checkTreeNode 12 85 12 [1,9,0,11,4,8,6,7,0,3,2] [] [] t145047 = true := by
  dsimp only [t145047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177923_ok]
  decide +kernel
def t145046 : CertTree := (.conflictDup 0 3 5 8)
theorem t145046_ok : checkTreeNode 12 85 12 [1,9,11,0,4,8,6,7,0,3,2] [] [] t145046 = true := by
  decide +kernel
def t145045 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145045_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,6,7,0,3,2] [11] [] t145045 = true := by
  decide +kernel
def t145044 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t145044_ok : checkTreeNode 12 85 12 [1,9,0,8,4,0,6,7,11,3,2] [] [] t145044 = true := by
  decide +kernel
def t145043 : CertTree := (.advance 3 5 t177922)
theorem t145043_ok : checkTreeNode 12 85 12 [1,9,0,8,4,11,6,7,0,3,2] [] [] t145043 = true := by
  dsimp only [t145043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177922_ok]
  decide +kernel
def t145042 : CertTree := (.advance 3 5 t177921)
theorem t145042_ok : checkTreeNode 12 85 12 [1,9,11,8,4,0,6,7,0,3,2] [] [] t145042 = true := by
  dsimp only [t145042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177921_ok]
  decide +kernel
def t145041 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145041_ok : checkTreeNode 12 85 12 [1,9,0,8,4,0,6,7,0,3,2] [11] [] t145041 = true := by
  decide +kernel
def t145040 : CertTree := (.conflictDup 0 3 7 9)
theorem t145040_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,6,7,11,3,2] [] [] t145040 = true := by
  decide +kernel
def t145039 : CertTree := (.conflictDup 1 3 5 7)
theorem t145039_ok : checkTreeNode 12 85 12 [1,9,8,0,4,11,6,7,0,3,2] [] [] t145039 = true := by
  decide +kernel
def t145038 : CertTree := (.branch false t177918 [(5,t177919),(8,t177920)])
theorem t145038_ok : checkTreeNode 12 85 12 [1,9,8,11,4,0,6,7,0,3,2] [] [] t145038 = true := by
  dsimp only [t145038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177918_ok,t177919_ok,t177920_ok]
  decide +kernel
def t145037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145037_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,6,7,0,3,2] [11] [] t145037 = true := by
  decide +kernel
def t145036 : CertTree := (.conflictDup 5 7 8 11)
theorem t145036_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,6,7,11,3,2] [] [] t145036 = true := by
  decide +kernel
def t145035 : CertTree := (.branch false t177915 [(2,t177916),(8,t177917)])
theorem t145035_ok : checkTreeNode 12 85 12 [1,8,0,11,4,10,6,7,0,3,2] [] [] t145035 = true := by
  dsimp only [t145035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177915_ok,t177916_ok,t177917_ok]
  decide +kernel
def t145034 : CertTree := (.conflictDup 0 3 4 7)
theorem t145034_ok : checkTreeNode 12 85 12 [1,8,11,0,4,10,6,7,0,3,2] [] [] t145034 = true := by
  decide +kernel
def t145033 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145033_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,6,7,0,3,2] [11] [] t145033 = true := by
  decide +kernel
def t145032 : CertTree := (.conflictDup 3 5 8 10)
theorem t145032_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,6,7,11,3,2] [] [] t145032 = true := by
  decide +kernel
def t145031 : CertTree := (.branch false t177912 [(2,t177913),(8,t177914)])
theorem t145031_ok : checkTreeNode 12 85 12 [1,8,0,10,4,11,6,7,0,3,2] [] [] t145031 = true := by
  dsimp only [t145031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177912_ok,t177913_ok,t177914_ok]
  decide +kernel
def t145030 : CertTree := (.branch false t177909 [(5,t177910),(8,t177911)])
theorem t145030_ok : checkTreeNode 12 85 12 [1,8,11,10,4,0,6,7,0,3,2] [] [] t145030 = true := by
  dsimp only [t145030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177909_ok,t177910_ok,t177911_ok]
  decide +kernel
def t145029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145029_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,6,7,0,3,2] [11] [] t145029 = true := by
  decide +kernel
def t145028 : CertTree := (.conflictDup 1 3 7 9)
theorem t145028_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,6,7,11,3,2] [] [] t145028 = true := by
  decide +kernel
def t145027 : CertTree := (.branch false t177906 [(3,t177907),(8,t177908)])
theorem t145027_ok : checkTreeNode 12 85 12 [1,8,10,0,4,11,6,7,0,3,2] [] [] t145027 = true := by
  dsimp only [t145027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177906_ok,t177907_ok,t177908_ok]
  decide +kernel
def t145026 : CertTree := (.branch false t177903 [(5,t177904),(8,t177905)])
theorem t145026_ok : checkTreeNode 12 85 12 [1,8,10,11,4,0,6,7,0,3,2] [] [] t145026 = true := by
  dsimp only [t145026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177903_ok,t177904_ok,t177905_ok]
  decide +kernel
def t145025 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145025_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,6,7,0,3,2] [11] [] t145025 = true := by
  decide +kernel
def t105786 : CertTree := (.conflictDup 4 6 8 10)
theorem t105786_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,8,6,10,3,2] [] [] t105786 = true := by
  decide +kernel
def t105785 : CertTree := (.conflictDup 3 5 6 8)
theorem t105785_ok : checkTreeNode 12 85 11 [1,0,7,10,4,9,8,6,0,3,2] [] [] t105785 = true := by
  decide +kernel
def t105784 : CertTree := (.conflictDup 1 3 5 7)
theorem t105784_ok : checkTreeNode 12 85 11 [1,10,7,0,4,9,8,6,0,3,2] [] [] t105784 = true := by
  decide +kernel
def t105783 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105783_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,8,6,0,3,2] [10] [] t105783 = true := by
  decide +kernel
def t105782 : CertTree := (.branch false t145119 [(3,t145120),(5,t145121),(8,t145122)])
theorem t105782_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,8,6,0,3,2] [] [] t105782 = true := by
  dsimp only [t105782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145119_ok,t145120_ok,t145121_ok,t145122_ok]
  decide +kernel
def t105781 : CertTree := (.conflictDup 6 8 8 11)
theorem t105781_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,9,6,10,3,2] [] [] t105781 = true := by
  decide +kernel
def t105780 : CertTree := (.conflictDup 2 4 5 7)
theorem t105780_ok : checkTreeNode 12 85 11 [1,0,7,10,4,8,9,6,0,3,2] [] [] t105780 = true := by
  decide +kernel
def t105779 : CertTree := (.conflictDup 1 3 5 7)
theorem t105779_ok : checkTreeNode 12 85 11 [1,10,7,0,4,8,9,6,0,3,2] [] [] t105779 = true := by
  decide +kernel
def t105778 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105778_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,9,6,0,3,2] [10] [] t105778 = true := by
  decide +kernel
def t105777 : CertTree := (.branch false t145115 [(3,t145116),(6,t145117),(8,t145118)])
theorem t105777_ok : checkTreeNode 12 85 11 [1,9,7,0,4,8,0,6,0,3,2] [] [] t105777 = true := by
  dsimp only [t105777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145115_ok,t145116_ok,t145117_ok,t145118_ok]
  decide +kernel
def t105776 : CertTree := (.conflictDup 1 3 8 11)
theorem t105776_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,0,6,10,3,2] [] [] t105776 = true := by
  decide +kernel
def t105775 : CertTree := (.conflictDup 0 3 6 8)
theorem t105775_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,10,6,0,3,2] [] [] t105775 = true := by
  decide +kernel
def t105774 : CertTree := (.branch false t145111 [(3,t145112),(6,t145113),(8,t145114)])
theorem t105774_ok : checkTreeNode 12 85 11 [1,8,7,0,4,10,0,6,0,3,2] [] [] t105774 = true := by
  dsimp only [t105774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145111_ok,t145112_ok,t145113_ok,t145114_ok]
  decide +kernel
def t105773 : CertTree := (.branch false t145107 [(5,t145108),(6,t145109),(8,t145110)])
theorem t105773_ok : checkTreeNode 12 85 11 [1,8,7,10,4,0,0,6,0,3,2] [] [] t105773 = true := by
  dsimp only [t105773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145107_ok,t145108_ok,t145109_ok,t145110_ok]
  decide +kernel
def t105772 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105772_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,0,6,0,3,2] [10] [] t105772 = true := by
  decide +kernel
def t105771 : CertTree := (.conflictDup 6 8 8 11)
theorem t105771_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,9,6,10,3,2] [] [] t105771 = true := by
  decide +kernel
def t105770 : CertTree := (.branch false t145103 [(2,t145104),(3,t145105),(8,t145106)])
theorem t105770_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,9,6,0,3,2] [] [] t105770 = true := by
  dsimp only [t105770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145103_ok,t145104_ok,t145105_ok,t145106_ok]
  decide +kernel
def t105769 : CertTree := (.branch false t145099 [(2,t145100),(5,t145101),(8,t145102)])
theorem t105769_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,9,6,0,3,2] [] [] t105769 = true := by
  dsimp only [t105769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145099_ok,t145100_ok,t145101_ok,t145102_ok]
  decide +kernel
def t105768 : CertTree := (.branch false t145095 [(3,t145096),(5,t145097),(8,t145098)])
theorem t105768_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,9,6,0,3,2] [] [] t105768 = true := by
  dsimp only [t105768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145095_ok,t145096_ok,t145097_ok,t145098_ok]
  decide +kernel
def t105767 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105767_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,9,6,0,3,2] [10] [] t105767 = true := by
  decide +kernel
def t105766 : CertTree := (.conflictDup 4 6 8 10)
theorem t105766_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,0,6,10,3,2] [] [] t105766 = true := by
  decide +kernel
def t105765 : CertTree := (.branch false t145091 [(2,t145092),(3,t145093),(8,t145094)])
theorem t105765_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,10,6,0,3,2] [] [] t105765 = true := by
  dsimp only [t105765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145091_ok,t145092_ok,t145093_ok,t145094_ok]
  decide +kernel
def t105764 : CertTree := (.branch false t145087 [(2,t145088),(6,t145089),(8,t145090)])
theorem t105764_ok : checkTreeNode 12 85 11 [1,7,0,10,4,9,0,6,0,3,2] [] [] t105764 = true := by
  dsimp only [t105764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145087_ok,t145088_ok,t145089_ok,t145090_ok]
  decide +kernel
def t105763 : CertTree := (.branch false t145083 [(3,t145084),(6,t145085),(8,t145086)])
theorem t105763_ok : checkTreeNode 12 85 11 [1,7,10,0,4,9,0,6,0,3,2] [] [] t105763 = true := by
  dsimp only [t105763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145083_ok,t145084_ok,t145085_ok,t145086_ok]
  decide +kernel
def t105762 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105762_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,0,6,0,3,2] [10] [] t105762 = true := by
  decide +kernel
def t105761 : CertTree := (.conflictDup 3 5 8 10)
theorem t105761_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,0,6,10,3,2] [] [] t105761 = true := by
  decide +kernel
def t105760 : CertTree := (.branch false t145079 [(2,t145080),(5,t145081),(8,t145082)])
theorem t105760_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,10,6,0,3,2] [] [] t105760 = true := by
  dsimp only [t105760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145079_ok,t145080_ok,t145081_ok,t145082_ok]
  decide +kernel
def t105759 : CertTree := (.branch false t145075 [(2,t145076),(6,t145077),(8,t145078)])
theorem t105759_ok : checkTreeNode 12 85 11 [1,7,0,9,4,10,0,6,0,3,2] [] [] t105759 = true := by
  dsimp only [t105759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145075_ok,t145076_ok,t145077_ok,t145078_ok]
  decide +kernel
def t105758 : CertTree := (.branch false t145071 [(5,t145072),(6,t145073),(8,t145074)])
theorem t105758_ok : checkTreeNode 12 85 11 [1,7,10,9,4,0,0,6,0,3,2] [] [] t105758 = true := by
  dsimp only [t105758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145071_ok,t145072_ok,t145073_ok,t145074_ok]
  decide +kernel
def t105757 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105757_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,0,6,0,3,2] [10] [] t105757 = true := by
  decide +kernel
def t105756 : CertTree := (.conflictDup 1 3 7 9)
theorem t105756_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,0,6,10,3,2] [] [] t105756 = true := by
  decide +kernel
def t105755 : CertTree := (.conflictDup 1 3 6 8)
theorem t105755_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,10,6,0,3,2] [] [] t105755 = true := by
  decide +kernel
def t105754 : CertTree := (.branch false t145067 [(3,t145068),(6,t145069),(8,t145070)])
theorem t105754_ok : checkTreeNode 12 85 11 [1,7,9,0,4,10,0,6,0,3,2] [] [] t105754 = true := by
  dsimp only [t105754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145067_ok,t145068_ok,t145069_ok,t145070_ok]
  decide +kernel
def t105753 : CertTree := (.branch false t145063 [(5,t145064),(6,t145065),(8,t145066)])
theorem t105753_ok : checkTreeNode 12 85 11 [1,7,9,10,4,0,0,6,0,3,2] [] [] t105753 = true := by
  dsimp only [t105753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145063_ok,t145064_ok,t145065_ok,t145066_ok]
  decide +kernel
def t105752 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105752_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,0,6,0,3,2] [10] [] t105752 = true := by
  decide +kernel
def t105751 : CertTree := (.branch false t145059 [(1,t145060),(3,t145061),(7,t145062)])
theorem t105751_ok : checkTreeNode 12 85 11 [1,0,8,0,4,9,6,0,7,3,2] [] [] t105751 = true := by
  dsimp only [t105751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145059_ok,t145060_ok,t145061_ok,t145062_ok]
  decide +kernel
def t105750 : CertTree := (.branch false t145055 [(1,t145056),(5,t145057),(7,t145058)])
theorem t105750_ok : checkTreeNode 12 85 11 [1,0,8,9,4,0,6,0,7,3,2] [] [] t105750 = true := by
  dsimp only [t105750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145055_ok,t145056_ok,t145057_ok,t145058_ok]
  decide +kernel
def t105749 : CertTree := (.branch false t145050 [(2,t145051),(3,t145052),(5,t145053),(7,t145054)])
theorem t105749_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,6,0,7,3,2] [] [] t105749 = true := by
  dsimp only [t105749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145050_ok,t145051_ok,t145052_ok,t145053_ok,t145054_ok]
  decide +kernel
def t105748 : CertTree := (.conflictDup 6 8 8 10)
theorem t105748_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,6,7,10,3,2] [] [] t105748 = true := by
  decide +kernel
def t105747 : CertTree := (.conflictDup 3 5 5 7)
theorem t105747_ok : checkTreeNode 12 85 11 [1,0,9,10,4,8,6,7,0,3,2] [] [] t105747 = true := by
  decide +kernel
def t105746 : CertTree := (.advance 0 2 t145049)
theorem t105746_ok : checkTreeNode 12 85 11 [1,10,9,0,4,8,6,7,0,3,2] [] [] t105746 = true := by
  dsimp only [t105746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145049_ok]
  decide +kernel
def t105745 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105745_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,6,7,0,3,2] [10] [] t105745 = true := by
  decide +kernel
def t105744 : CertTree := (.branch false t145045 [(2,t145046),(3,t145047),(8,t145048)])
theorem t105744_ok : checkTreeNode 12 85 11 [1,9,0,0,4,8,6,7,0,3,2] [] [] t105744 = true := by
  dsimp only [t105744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145045_ok,t145046_ok,t145047_ok,t145048_ok]
  decide +kernel
def t105743 : CertTree := (.branch false t145041 [(2,t145042),(5,t145043),(8,t145044)])
theorem t105743_ok : checkTreeNode 12 85 11 [1,9,0,8,4,0,6,7,0,3,2] [] [] t105743 = true := by
  dsimp only [t105743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145041_ok,t145042_ok,t145043_ok,t145044_ok]
  decide +kernel
def t105742 : CertTree := (.branch false t145037 [(3,t145038),(5,t145039),(8,t145040)])
theorem t105742_ok : checkTreeNode 12 85 11 [1,9,8,0,4,0,6,7,0,3,2] [] [] t105742 = true := by
  dsimp only [t105742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145037_ok,t145038_ok,t145039_ok,t145040_ok]
  decide +kernel
def t105741 : CertTree := (.conflictDup 6 8 8 10)
theorem t105741_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,6,7,10,3,2] [] [] t105741 = true := by
  decide +kernel
def t105740 : CertTree := (.branch false t145033 [(2,t145034),(3,t145035),(8,t145036)])
theorem t105740_ok : checkTreeNode 12 85 11 [1,8,0,0,4,10,6,7,0,3,2] [] [] t105740 = true := by
  dsimp only [t105740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145033_ok,t145034_ok,t145035_ok,t145036_ok]
  decide +kernel
def t105739 : CertTree := (.branch false t145029 [(2,t145030),(5,t145031),(8,t145032)])
theorem t105739_ok : checkTreeNode 12 85 11 [1,8,0,10,4,0,6,7,0,3,2] [] [] t105739 = true := by
  dsimp only [t105739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145029_ok,t145030_ok,t145031_ok,t145032_ok]
  decide +kernel
def t105738 : CertTree := (.branch false t145025 [(3,t145026),(5,t145027),(8,t145028)])
theorem t105738_ok : checkTreeNode 12 85 11 [1,8,10,0,4,0,6,7,0,3,2] [] [] t105738 = true := by
  dsimp only [t105738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145025_ok,t145026_ok,t145027_ok,t145028_ok]
  decide +kernel
def t105737 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105737_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,6,7,0,3,2] [10] [] t105737 = true := by
  decide +kernel
def t67933 : CertTree := (.conflictDup 6 8 8 11)
theorem t67933_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,8,6,9,3,2] [] [] t67933 = true := by
  decide +kernel
def t67932 : CertTree := (.branch false t105783 [(1,t105784),(3,t105785),(8,t105786)])
theorem t67932_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,8,6,0,3,2] [] [] t67932 = true := by
  dsimp only [t67932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105783_ok,t105784_ok,t105785_ok,t105786_ok]
  decide +kernel
def t67931 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67931_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,8,6,0,3,2] [] [] t67931 = true := by
  decide +kernel
def t67930 : CertTree := (.advance 0 2 t105782)
theorem t67930_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,8,6,0,3,2] [] [] t67930 = true := by
  dsimp only [t67930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105782_ok]
  decide +kernel
def t67929 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67929_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,8,6,0,3,2] [9] [] t67929 = true := by
  decide +kernel
def t67928 : CertTree := (.conflictDup 4 6 8 10)
theorem t67928_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,0,6,9,3,2] [] [] t67928 = true := by
  decide +kernel
def t67927 : CertTree := (.branch false t105778 [(1,t105779),(3,t105780),(8,t105781)])
theorem t67927_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,9,6,0,3,2] [] [] t67927 = true := by
  dsimp only [t67927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105778_ok,t105779_ok,t105780_ok,t105781_ok]
  decide +kernel
def t67926 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67926_ok : checkTreeNode 12 85 10 [1,0,7,9,4,8,0,6,0,3,2] [] [] t67926 = true := by
  decide +kernel
def t67925 : CertTree := (.advance 0 2 t105777)
theorem t67925_ok : checkTreeNode 12 85 10 [1,9,7,0,4,8,0,6,0,3,2] [] [] t67925 = true := by
  dsimp only [t67925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105777_ok]
  decide +kernel
def t67924 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67924_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,0,6,0,3,2] [9] [] t67924 = true := by
  decide +kernel
def t67923 : CertTree := (.branch false t105772 [(3,t105773),(5,t105774),(6,t105775),(8,t105776)])
theorem t67923_ok : checkTreeNode 12 85 10 [1,8,7,0,4,0,0,6,0,3,2] [] [] t67923 = true := by
  dsimp only [t67923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105772_ok,t105773_ok,t105774_ok,t105775_ok,t105776_ok]
  decide +kernel
def t67922 : CertTree := (.dual 10 [(1,p 0x2678c628b2c318818c2),(1,p 0x2268c628b1c318818c2),(2,p 0x44d18c51618c6)] [])
theorem t67922_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,0,6,9,3,2] [] [] t67922 = true := by
  decide +kernel
def t67921 : CertTree := (.branch false t105767 [(2,t105768),(3,t105769),(5,t105770),(8,t105771)])
theorem t67921_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,9,6,0,3,2] [] [] t67921 = true := by
  dsimp only [t67921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105767_ok,t105768_ok,t105769_ok,t105770_ok,t105771_ok]
  decide +kernel
def t67920 : CertTree := (.branch false t105762 [(2,t105763),(3,t105764),(6,t105765),(8,t105766)])
theorem t67920_ok : checkTreeNode 12 85 10 [1,7,0,0,4,9,0,6,0,3,2] [] [] t67920 = true := by
  dsimp only [t67920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105762_ok,t105763_ok,t105764_ok,t105765_ok,t105766_ok]
  decide +kernel
def t67919 : CertTree := (.branch false t105757 [(2,t105758),(5,t105759),(6,t105760),(8,t105761)])
theorem t67919_ok : checkTreeNode 12 85 10 [1,7,0,9,4,0,0,6,0,3,2] [] [] t67919 = true := by
  dsimp only [t67919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105757_ok,t105758_ok,t105759_ok,t105760_ok,t105761_ok]
  decide +kernel
def t67918 : CertTree := (.branch false t105752 [(3,t105753),(5,t105754),(6,t105755),(8,t105756)])
theorem t67918_ok : checkTreeNode 12 85 10 [1,7,9,0,4,0,0,6,0,3,2] [] [] t67918 = true := by
  dsimp only [t67918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105752_ok,t105753_ok,t105754_ok,t105755_ok,t105756_ok]
  decide +kernel
def t67917 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t67917_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,0,6,0,3,2] [9] [] t67917 = true := by
  decide +kernel
def t67916 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67916_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,9,7,3,2] [] [] t67916 = true := by
  decide +kernel
def t67915 : CertTree := (.advance 8 10 t105751)
theorem t67915_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,6,0,7,3,2] [] [] t67915 = true := by
  dsimp only [t67915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105751_ok]
  decide +kernel
def t67914 : CertTree := (.advance 8 10 t105750)
theorem t67914_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,6,0,7,3,2] [] [] t67914 = true := by
  dsimp only [t67914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105750_ok]
  decide +kernel
def t67913 : CertTree := (.conflictDup 0 2 8 10)
theorem t67913_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,6,0,7,3,2] [] [] t67913 = true := by
  decide +kernel
def t67912 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67912_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,0,7,3,2] [9] [] t67912 = true := by
  decide +kernel
def t67911 : CertTree := (.advance 8 10 t105749)
theorem t67911_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,6,0,7,3,2] [] [] t67911 = true := by
  dsimp only [t67911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105749_ok]
  decide +kernel
def t67910 : CertTree := (.conflictDup 5 7 8 11)
theorem t67910_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,6,7,9,3,2] [] [] t67910 = true := by
  decide +kernel
def t67909 : CertTree := (.conflictDup 3 5 6 8)
theorem t67909_ok : checkTreeNode 12 85 10 [1,0,0,9,4,8,6,7,0,3,2] [] [] t67909 = true := by
  decide +kernel
def t67908 : CertTree := (.branch false t105745 [(1,t105746),(3,t105747),(8,t105748)])
theorem t67908_ok : checkTreeNode 12 85 10 [1,0,9,0,4,8,6,7,0,3,2] [] [] t67908 = true := by
  dsimp only [t67908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105745_ok,t105746_ok,t105747_ok,t105748_ok]
  decide +kernel
def t67907 : CertTree := (.advance 0 2 t105744)
theorem t67907_ok : checkTreeNode 12 85 10 [1,9,0,0,4,8,6,7,0,3,2] [] [] t67907 = true := by
  dsimp only [t67907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105744_ok]
  decide +kernel
def t67906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67906_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,6,7,0,3,2] [9] [] t67906 = true := by
  decide +kernel
def t67905 : CertTree := (.conflictDup 3 5 8 10)
theorem t67905_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,6,7,9,3,2] [] [] t67905 = true := by
  decide +kernel
def t67904 : CertTree := (.conflictDup 4 6 6 8)
theorem t67904_ok : checkTreeNode 12 85 10 [1,0,0,8,4,9,6,7,0,3,2] [] [] t67904 = true := by
  decide +kernel
def t67903 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67903_ok : checkTreeNode 12 85 10 [1,0,9,8,4,0,6,7,0,3,2] [] [] t67903 = true := by
  decide +kernel
def t67902 : CertTree := (.advance 0 2 t105743)
theorem t67902_ok : checkTreeNode 12 85 10 [1,9,0,8,4,0,6,7,0,3,2] [] [] t67902 = true := by
  dsimp only [t67902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105743_ok]
  decide +kernel
def t67901 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67901_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,6,7,0,3,2] [9] [] t67901 = true := by
  decide +kernel
def t67900 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67900_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,7,9,3,2] [] [] t67900 = true := by
  decide +kernel
def t67899 : CertTree := (.conflictDup 4 6 6 8)
theorem t67899_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,6,7,0,3,2] [] [] t67899 = true := by
  decide +kernel
def t67898 : CertTree := (.conflictDup 3 5 6 8)
theorem t67898_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,6,7,0,3,2] [] [] t67898 = true := by
  decide +kernel
def t67897 : CertTree := (.advance 0 2 t105742)
theorem t67897_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,6,7,0,3,2] [] [] t67897 = true := by
  dsimp only [t67897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105742_ok]
  decide +kernel
def t67896 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67896_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,7,0,3,2] [9] [] t67896 = true := by
  decide +kernel
def t67895 : CertTree := (.branch false t105737 [(2,t105738),(3,t105739),(5,t105740),(8,t105741)])
theorem t67895_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,6,7,0,3,2] [] [] t67895 = true := by
  dsimp only [t67895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105737_ok,t105738_ok,t105739_ok,t105740_ok,t105741_ok]
  decide +kernel
def t36501 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36501_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,6,8,3,2] [] [] t36501 = true := by
  decide +kernel
def t36500 : CertTree := (.branch false t67929 [(1,t67930),(3,t67931),(5,t67932),(8,t67933)])
theorem t36500_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,8,6,0,3,2] [] [] t36500 = true := by
  dsimp only [t36500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67929_ok,t67930_ok,t67931_ok,t67932_ok,t67933_ok]
  decide +kernel
def t36499 : CertTree := (.branch false t67924 [(1,t67925),(3,t67926),(6,t67927),(8,t67928)])
theorem t36499_ok : checkTreeNode 12 85 9 [1,0,7,0,4,8,0,6,0,3,2] [] [] t36499 = true := by
  dsimp only [t36499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67924_ok,t67925_ok,t67926_ok,t67927_ok,t67928_ok]
  decide +kernel
def t36498 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36498_ok : checkTreeNode 12 85 9 [1,0,7,8,4,0,0,6,0,3,2] [] [] t36498 = true := by
  decide +kernel
def t36497 : CertTree := (.advance 0 2 t67923)
theorem t36497_ok : checkTreeNode 12 85 9 [1,8,7,0,4,0,0,6,0,3,2] [] [] t36497 = true := by
  dsimp only [t36497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67923_ok]
  decide +kernel
def t36496 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36496_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,6,0,3,2] [8] [] t36496 = true := by
  decide +kernel
def t36495 : CertTree := (.branch false t67917 [(2,t67918),(3,t67919),(5,t67920),(6,t67921),(8,t67922)])
theorem t36495_ok : checkTreeNode 12 85 9 [1,7,0,0,4,0,0,6,0,3,2] [] [] t36495 = true := by
  dsimp only [t36495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67917_ok,t67918_ok,t67919_ok,t67920_ok,t67921_ok,t67922_ok]
  decide +kernel
def t36494 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36494_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,8,7,3,2] [] [] t36494 = true := by
  decide +kernel
def t36493 : CertTree := (.conflictDup 4 6 8 11)
theorem t36493_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,6,0,7,3,2] [] [] t36493 = true := by
  decide +kernel
def t36492 : CertTree := (.conflictDup 3 5 8 11)
theorem t36492_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,6,0,7,3,2] [] [] t36492 = true := by
  decide +kernel
def t36491 : CertTree := (.branch false t67912 [(1,t67913),(3,t67914),(5,t67915),(7,t67916)])
theorem t36491_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,6,0,7,3,2] [] [] t36491 = true := by
  dsimp only [t36491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67912_ok,t67913_ok,t67914_ok,t67915_ok,t67916_ok]
  decide +kernel
def t36490 : CertTree := (.advance 0 2 t67911)
theorem t36490_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,6,0,7,3,2] [] [] t36490 = true := by
  dsimp only [t36490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67911_ok]
  decide +kernel
def t36489 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36489_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,0,7,3,2] [8] [] t36489 = true := by
  decide +kernel
def t36488 : CertTree := (.conflictDup 6 8 8 11)
theorem t36488_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,7,8,3,2] [] [] t36488 = true := by
  decide +kernel
def t36487 : CertTree := (.branch false t67906 [(1,t67907),(2,t67908),(3,t67909),(8,t67910)])
theorem t36487_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,6,7,0,3,2] [] [] t36487 = true := by
  dsimp only [t36487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67906_ok,t67907_ok,t67908_ok,t67909_ok,t67910_ok]
  decide +kernel
def t36486 : CertTree := (.branch false t67901 [(1,t67902),(2,t67903),(5,t67904),(8,t67905)])
theorem t36486_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,6,7,0,3,2] [] [] t36486 = true := by
  dsimp only [t36486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67901_ok,t67902_ok,t67903_ok,t67904_ok,t67905_ok]
  decide +kernel
def t36485 : CertTree := (.branch false t67896 [(1,t67897),(3,t67898),(5,t67899),(8,t67900)])
theorem t36485_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,6,7,0,3,2] [] [] t36485 = true := by
  dsimp only [t36485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67896_ok,t67897_ok,t67898_ok,t67899_ok,t67900_ok]
  decide +kernel
def t36484 : CertTree := (.advance 0 2 t67895)
theorem t36484_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,6,7,0,3,2] [] [] t36484 = true := by
  dsimp only [t36484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67895_ok]
  decide +kernel
def t36483 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36483_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,7,0,3,2] [8] [] t36483 = true := by
  decide +kernel
def t18482 : CertTree := (.branch false t36496 [(1,t36497),(3,t36498),(5,t36499),(6,t36500),(8,t36501)])
theorem t18482_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,0,6,0,3,2] [] [] t18482 = true := by
  dsimp only [t18482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36496_ok,t36497_ok,t36498_ok,t36499_ok,t36500_ok,t36501_ok]
  decide +kernel
def t18481 : CertTree := (.advance 0 2 t36495)
theorem t18481_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,0,6,0,3,2] [] [] t18481 = true := by
  dsimp only [t18481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36495_ok]
  decide +kernel
def t18480 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18480_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,6,0,3,2] [7] [] t18480 = true := by
  decide +kernel
def t18479 : CertTree := (.branch false t36489 [(1,t36490),(2,t36491),(3,t36492),(5,t36493),(7,t36494)])
theorem t18479_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,0,7,3,2] [] [] t18479 = true := by
  dsimp only [t18479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36489_ok,t36490_ok,t36491_ok,t36492_ok,t36493_ok,t36494_ok]
  decide +kernel
def t18478 : CertTree := (.branch false t36483 [(1,t36484),(2,t36485),(3,t36486),(5,t36487),(8,t36488)])
theorem t18478_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,7,0,3,2] [] [] t18478 = true := by
  dsimp only [t18478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36483_ok,t36484_ok,t36485_ok,t36486_ok,t36487_ok,t36488_ok]
  decide +kernel
end Pure12L85
