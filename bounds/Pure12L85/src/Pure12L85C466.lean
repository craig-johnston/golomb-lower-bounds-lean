import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201779 : CertTree := (.conflictDup 5 7 7 9)
theorem t201779_ok : checkTreeNode 12 85 15 [1,2,0,7,6,5,14,10,9,8,4] [] [] t201779 = true := by
  decide +kernel
def t201778 : CertTree := (.conflictDup 2 4 8 11)
theorem t201778_ok : checkTreeNode 12 85 15 [1,2,14,7,6,5,0,10,9,8,4] [] [] t201778 = true := by
  decide +kernel
def t201777 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201777_ok : checkTreeNode 12 85 15 [1,2,0,7,6,5,0,10,9,8,4] [14] [] t201777 = true := by
  decide +kernel
def t187026 : CertTree := (.conflictDup 4 7 7 9)
theorem t187026_ok : checkTreeNode 12 85 14 [1,2,0,10,6,5,9,13,7,8,4] [] [] t187026 = true := by
  decide +kernel
def t187025 : CertTree := (.conflictDup 1 3 8 10)
theorem t187025_ok : checkTreeNode 12 85 14 [1,2,13,10,6,5,9,0,7,8,4] [] [] t187025 = true := by
  decide +kernel
def t187024 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187024_ok : checkTreeNode 12 85 14 [1,2,0,10,6,5,9,0,7,8,4] [13] [] t187024 = true := by
  decide +kernel
def t187023 : CertTree := (.conflictDup 5 7 8 10)
theorem t187023_ok : checkTreeNode 12 85 14 [1,2,0,9,6,5,13,7,10,8,4] [] [] t187023 = true := by
  decide +kernel
def t187022 : CertTree := (.conflictDup 2 4 8 11)
theorem t187022_ok : checkTreeNode 12 85 14 [1,2,13,9,6,5,0,7,10,8,4] [] [] t187022 = true := by
  decide +kernel
def t187021 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187021_ok : checkTreeNode 12 85 14 [1,2,0,9,6,5,0,7,10,8,4] [13] [] t187021 = true := by
  decide +kernel
def t187020 : CertTree := (.branch false t201777 [(2,t201778),(6,t201779)])
theorem t187020_ok : checkTreeNode 12 85 14 [1,2,0,7,6,5,0,10,9,8,4] [] [] t187020 = true := by
  dsimp only [t187020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201777_ok,t201778_ok,t201779_ok]
  decide +kernel
def t158929 : CertTree := (.branch false t187024 [(2,t187025),(7,t187026)])
theorem t158929_ok : checkTreeNode 12 85 13 [1,2,0,10,6,5,9,0,7,8,4] [] [] t158929 = true := by
  dsimp only [t158929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187024_ok,t187025_ok,t187026_ok]
  decide +kernel
def t158928 : CertTree := (.conflictDup 4 7 7 9)
theorem t158928_ok : checkTreeNode 12 85 13 [1,2,0,9,6,5,8,12,7,10,4] [] [] t158928 = true := by
  decide +kernel
def t158927 : CertTree := (.conflictDup 1 3 9 11)
theorem t158927_ok : checkTreeNode 12 85 13 [1,2,12,9,6,5,8,0,7,10,4] [] [] t158927 = true := by
  decide +kernel
def t158926 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158926_ok : checkTreeNode 12 85 13 [1,2,0,9,6,5,8,0,7,10,4] [12] [] t158926 = true := by
  decide +kernel
def t158925 : CertTree := (.conflictDup 5 7 7 9)
theorem t158925_ok : checkTreeNode 12 85 13 [1,2,0,8,6,5,12,10,7,9,4] [] [] t158925 = true := by
  decide +kernel
def t158924 : CertTree := (.conflictDup 2 4 8 11)
theorem t158924_ok : checkTreeNode 12 85 13 [1,2,12,8,6,5,0,10,7,9,4] [] [] t158924 = true := by
  decide +kernel
def t158923 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158923_ok : checkTreeNode 12 85 13 [1,2,0,8,6,5,0,10,7,9,4] [12] [] t158923 = true := by
  decide +kernel
def t158922 : CertTree := (.conflictDup 3 6 7 9)
theorem t158922_ok : checkTreeNode 12 85 13 [1,2,0,8,6,5,10,12,7,9,4] [] [] t158922 = true := by
  decide +kernel
def t158921 : CertTree := (.conflictDup 2 4 8 11)
theorem t158921_ok : checkTreeNode 12 85 13 [1,2,12,8,6,5,10,0,7,9,4] [] [] t158921 = true := by
  decide +kernel
def t158920 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158920_ok : checkTreeNode 12 85 13 [1,2,0,8,6,5,10,0,7,9,4] [12] [] t158920 = true := by
  decide +kernel
def t158919 : CertTree := (.branch false t187021 [(2,t187022),(6,t187023)])
theorem t158919_ok : checkTreeNode 12 85 13 [1,2,0,9,6,5,0,7,10,8,4] [] [] t158919 = true := by
  dsimp only [t158919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187021_ok,t187022_ok,t187023_ok]
  decide +kernel
def t158918 : CertTree := (.advance 3 5 t187020)
theorem t158918_ok : checkTreeNode 12 85 13 [1,2,0,7,6,5,0,10,9,8,4] [] [] t158918 = true := by
  dsimp only [t158918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187020_ok]
  decide +kernel
def t119777 : CertTree := (.advance 9 11 t158929)
theorem t119777_ok : checkTreeNode 12 85 12 [1,2,0,10,6,5,9,0,7,8,4] [] [] t119777 = true := by
  dsimp only [t119777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158929_ok]
  decide +kernel
def t119776 : CertTree := (.branch false t158926 [(2,t158927),(7,t158928)])
theorem t119776_ok : checkTreeNode 12 85 12 [1,2,0,9,6,5,8,0,7,10,4] [] [] t119776 = true := by
  dsimp only [t119776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158926_ok,t158927_ok,t158928_ok]
  decide +kernel
def t119775 : CertTree := (.branch false t158923 [(2,t158924),(6,t158925)])
theorem t119775_ok : checkTreeNode 12 85 12 [1,2,0,8,6,5,0,10,7,9,4] [] [] t119775 = true := by
  dsimp only [t119775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158923_ok,t158924_ok,t158925_ok]
  decide +kernel
def t119774 : CertTree := (.branch false t158920 [(2,t158921),(7,t158922)])
theorem t119774_ok : checkTreeNode 12 85 12 [1,2,0,8,6,5,10,0,7,9,4] [] [] t119774 = true := by
  dsimp only [t119774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158920_ok,t158921_ok,t158922_ok]
  decide +kernel
def t119773 : CertTree := (.advance 9 11 t158919)
theorem t119773_ok : checkTreeNode 12 85 12 [1,2,0,9,6,5,0,7,10,8,4] [] [] t119773 = true := by
  dsimp only [t119773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158919_ok]
  decide +kernel
def t119772 : CertTree := (.advance 9 11 t158918)
theorem t119772_ok : checkTreeNode 12 85 12 [1,2,0,7,6,5,0,10,9,8,4] [] [] t119772 = true := by
  dsimp only [t119772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158918_ok]
  decide +kernel
def t82164 : CertTree := (.conflictDup 6 8 8 11)
theorem t82164_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,10,9,7,8,4] [] [] t82164 = true := by
  decide +kernel
def t82163 : CertTree := (.conflictDup 3 5 7 9)
theorem t82163_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,0,9,7,8,4] [] [] t82163 = true := by
  decide +kernel
def t82162 : CertTree := (.conflictDup 1 3 9 11)
theorem t82162_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,0,9,7,8,4] [] [] t82162 = true := by
  decide +kernel
def t82161 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82161_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,0,9,7,8,4] [10] [] t82161 = true := by
  decide +kernel
def t82160 : CertTree := (.conflictDup 6 8 8 11)
theorem t82160_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,9,10,7,8,4] [] [] t82160 = true := by
  decide +kernel
def t82159 : CertTree := (.advance 4 6 t119777)
theorem t82159_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,9,0,7,8,4] [] [] t82159 = true := by
  dsimp only [t82159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119777_ok]
  decide +kernel
def t82158 : CertTree := (.conflictDup 1 3 9 11)
theorem t82158_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,9,0,7,8,4] [] [] t82158 = true := by
  decide +kernel
def t82157 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82157_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,9,0,7,8,4] [10] [] t82157 = true := by
  decide +kernel
def t82156 : CertTree := (.conflictDup 5 7 7 9)
theorem t82156_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,10,8,7,9,4] [] [] t82156 = true := by
  decide +kernel
def t82155 : CertTree := (.conflictDup 3 5 8 10)
theorem t82155_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,0,8,7,9,4] [] [] t82155 = true := by
  decide +kernel
def t82154 : CertTree := (.conflictDup 0 3 9 11)
theorem t82154_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,0,8,7,9,4] [] [] t82154 = true := by
  decide +kernel
def t82153 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82153_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,0,8,7,9,4] [10] [] t82153 = true := by
  decide +kernel
def t82152 : CertTree := (.advance 4 6 t119776)
theorem t82152_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,8,0,7,10,4] [] [] t82152 = true := by
  dsimp only [t82152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119776_ok]
  decide +kernel
def t82151 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t82151_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,8,10,7,0,4] [] [] t82151 = true := by
  decide +kernel
def t82150 : CertTree := (.conflictDup 0 3 5 7)
theorem t82150_ok : checkTreeNode 12 85 11 [1,2,10,9,6,5,8,0,7,0,4] [] [] t82150 = true := by
  decide +kernel
def t82149 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82149_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,8,0,7,0,4] [10] [] t82149 = true := by
  decide +kernel
def t82148 : CertTree := (.advance 4 6 t119775)
theorem t82148_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,0,10,7,9,4] [] [] t82148 = true := by
  dsimp only [t82148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119775_ok]
  decide +kernel
def t82147 : CertTree := (.advance 4 6 t119774)
theorem t82147_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,10,0,7,9,4] [] [] t82147 = true := by
  dsimp only [t82147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119774_ok]
  decide +kernel
def t82146 : CertTree := (.conflictDup 0 3 9 11)
theorem t82146_ok : checkTreeNode 12 85 11 [1,2,10,8,6,5,0,0,7,9,4] [] [] t82146 = true := by
  decide +kernel
def t82145 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t82145_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,0,0,7,9,4] [10] [] t82145 = true := by
  decide +kernel
def t82144 : CertTree := (.conflictDup 3 5 9 11)
theorem t82144_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,0,9,7,10,4] [] [] t82144 = true := by
  decide +kernel
def t82143 : CertTree := (.conflictDup 3 6 6 8)
theorem t82143_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,10,9,7,0,4] [] [] t82143 = true := by
  decide +kernel
def t82142 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t82142_ok : checkTreeNode 12 85 11 [1,2,10,8,6,5,0,9,7,0,4] [] [] t82142 = true := by
  decide +kernel
def t82141 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82141_ok : checkTreeNode 12 85 11 [1,2,0,8,6,5,0,9,7,0,4] [10] [] t82141 = true := by
  decide +kernel
def t82140 : CertTree := (.conflictDup 4 7 8 11)
theorem t82140_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,10,7,9,8,4] [] [] t82140 = true := by
  decide +kernel
def t82139 : CertTree := (.conflictDup 3 6 8 11)
theorem t82139_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,0,7,9,8,4] [] [] t82139 = true := by
  decide +kernel
def t82138 : CertTree := (.conflictDup 1 3 9 11)
theorem t82138_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,0,7,9,8,4] [] [] t82138 = true := by
  decide +kernel
def t82137 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82137_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,0,7,9,8,4] [10] [] t82137 = true := by
  decide +kernel
def t82136 : CertTree := (.dual 4 [(1,p 0xd24318818c2)] [])
theorem t82136_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,9,7,10,8,4] [] [] t82136 = true := by
  decide +kernel
def t82135 : CertTree := (.conflictDup 3 5 6 8)
theorem t82135_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,9,7,0,8,4] [] [] t82135 = true := by
  decide +kernel
def t82134 : CertTree := (.conflictDup 1 3 9 11)
theorem t82134_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,9,7,0,8,4] [] [] t82134 = true := by
  decide +kernel
def t82133 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82133_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,9,7,0,8,4] [10] [] t82133 = true := by
  decide +kernel
def t82132 : CertTree := (.advance 4 6 t119773)
theorem t82132_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,0,7,10,8,4] [] [] t82132 = true := by
  dsimp only [t82132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119773_ok]
  decide +kernel
def t82131 : CertTree := (.conflictDup 3 5 5 7)
theorem t82131_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,10,7,0,8,4] [] [] t82131 = true := by
  decide +kernel
def t82130 : CertTree := (.conflictDup 1 3 9 11)
theorem t82130_ok : checkTreeNode 12 85 11 [1,2,10,9,6,5,0,7,0,8,4] [] [] t82130 = true := by
  decide +kernel
def t82129 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82129_ok : checkTreeNode 12 85 11 [1,2,0,9,6,5,0,7,0,8,4] [10] [] t82129 = true := by
  decide +kernel
def t82128 : CertTree := (.conflictDup 4 7 8 11)
theorem t82128_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,10,7,8,9,4] [] [] t82128 = true := by
  decide +kernel
def t82127 : CertTree := (.conflictDup 3 6 8 11)
theorem t82127_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,0,7,8,9,4] [] [] t82127 = true := by
  decide +kernel
def t82126 : CertTree := (.conflictDup 0 3 9 11)
theorem t82126_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,0,7,8,9,4] [] [] t82126 = true := by
  decide +kernel
def t82125 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82125_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,0,7,8,9,4] [10] [] t82125 = true := by
  decide +kernel
def t82124 : CertTree := (.conflictDup 6 8 8 10)
theorem t82124_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,7,10,8,9,4] [] [] t82124 = true := by
  decide +kernel
def t82123 : CertTree := (.conflictDup 3 6 8 11)
theorem t82123_ok : checkTreeNode 12 85 11 [1,2,0,10,6,5,7,0,8,9,4] [] [] t82123 = true := by
  decide +kernel
def t82122 : CertTree := (.conflictDup 0 3 9 11)
theorem t82122_ok : checkTreeNode 12 85 11 [1,2,10,0,6,5,7,0,8,9,4] [] [] t82122 = true := by
  decide +kernel
def t82121 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82121_ok : checkTreeNode 12 85 11 [1,2,0,0,6,5,7,0,8,9,4] [10] [] t82121 = true := by
  decide +kernel
def t82120 : CertTree := (.advance 4 6 t119772)
theorem t82120_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,0,10,9,8,4] [] [] t82120 = true := by
  dsimp only [t82120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119772_ok]
  decide +kernel
def t82119 : CertTree := (.conflictDup 4 7 8 11)
theorem t82119_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,10,0,9,8,4] [] [] t82119 = true := by
  decide +kernel
def t82118 : CertTree := (.conflictDup 1 3 9 11)
theorem t82118_ok : checkTreeNode 12 85 11 [1,2,10,7,6,5,0,0,9,8,4] [] [] t82118 = true := by
  decide +kernel
def t82117 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t82117_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,0,0,9,8,4] [10] [] t82117 = true := by
  decide +kernel
def t82116 : CertTree := (.conflictDup 3 6 8 10)
theorem t82116_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,0,9,10,8,4] [] [] t82116 = true := by
  decide +kernel
def t82115 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t82115_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,10,9,0,8,4] [] [] t82115 = true := by
  decide +kernel
def t82114 : CertTree := (.conflictDup 1 3 9 11)
theorem t82114_ok : checkTreeNode 12 85 11 [1,2,10,7,6,5,0,9,0,8,4] [] [] t82114 = true := by
  decide +kernel
def t82113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t82113_ok : checkTreeNode 12 85 11 [1,2,0,7,6,5,0,9,0,8,4] [10] [] t82113 = true := by
  decide +kernel
def t46368 : CertTree := (.branch false t82161 [(2,t82162),(3,t82163),(6,t82164)])
theorem t46368_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,9,7,8,4] [] [] t46368 = true := by
  dsimp only [t46368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82161_ok,t82162_ok,t82163_ok,t82164_ok]
  decide +kernel
def t46367 : CertTree := (.branch false t82157 [(2,t82158),(3,t82159),(7,t82160)])
theorem t46367_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,9,0,7,8,4] [] [] t46367 = true := by
  dsimp only [t46367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82157_ok,t82158_ok,t82159_ok,t82160_ok]
  decide +kernel
def t46366 : CertTree := (.conflictDup 3 5 8 10)
theorem t46366_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,0,0,7,8,4] [] [] t46366 = true := by
  decide +kernel
def t46365 : CertTree := (.conflictDup 0 3 9 11)
theorem t46365_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,0,0,7,8,4] [] [] t46365 = true := by
  decide +kernel
def t46364 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t46364_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,0,7,8,4] [9] [] t46364 = true := by
  decide +kernel
def t46363 : CertTree := (.branch false t82153 [(2,t82154),(3,t82155),(6,t82156)])
theorem t46363_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,8,7,9,4] [] [] t46363 = true := by
  dsimp only [t46363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82153_ok,t82154_ok,t82155_ok,t82156_ok]
  decide +kernel
def t46362 : CertTree := (.dual 25 [(1,p 0x5cb5245a902d4714a30f34518828c2),(1,p 0x2e5a922d4816a38f2c518828c2),(2,p 0xb96a48b1c318818c2)] [])
theorem t46362_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,9,8,7,0,4] [] [] t46362 = true := by
  decide +kernel
def t46361 : CertTree := (.conflictDup 3 5 7 9)
theorem t46361_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,0,8,7,0,4] [] [] t46361 = true := by
  decide +kernel
def t46360 : CertTree := (.conflictDup 1 3 4 6)
theorem t46360_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,0,8,7,0,4] [] [] t46360 = true := by
  decide +kernel
def t46359 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46359_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,8,7,0,4] [9] [] t46359 = true := by
  decide +kernel
def t46358 : CertTree := (.conflictDup 5 7 9 11)
theorem t46358_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,8,0,7,9,4] [] [] t46358 = true := by
  decide +kernel
def t46357 : CertTree := (.dual 25 [(1,p 0x5cb5245a902d4714a30f34518828c2),(1,p 0x2e5a922d4816a38f2c518828c2),(2,p 0xb96a48b1c318818c2)] [])
theorem t46357_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,8,9,7,0,4] [] [] t46357 = true := by
  decide +kernel
def t46356 : CertTree := (.branch false t82149 [(2,t82150),(7,t82151),(9,t82152)])
theorem t46356_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,8,0,7,0,4] [] [] t46356 = true := by
  dsimp only [t46356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82149_ok,t82150_ok,t82151_ok,t82152_ok]
  decide +kernel
def t46355 : CertTree := (.conflictDup 1 3 4 6)
theorem t46355_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,8,0,7,0,4] [] [] t46355 = true := by
  decide +kernel
def t46354 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46354_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,8,0,7,0,4] [9] [] t46354 = true := by
  decide +kernel
def t46353 : CertTree := (.branch false t82145 [(2,t82146),(6,t82147),(7,t82148)])
theorem t46353_ok : checkTreeNode 12 85 10 [1,2,0,8,6,5,0,0,7,9,4] [] [] t46353 = true := by
  dsimp only [t46353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82145_ok,t82146_ok,t82147_ok,t82148_ok]
  decide +kernel
def t46352 : CertTree := (.branch false t82141 [(2,t82142),(6,t82143),(9,t82144)])
theorem t46352_ok : checkTreeNode 12 85 10 [1,2,0,8,6,5,0,9,7,0,4] [] [] t46352 = true := by
  dsimp only [t46352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82141_ok,t82142_ok,t82143_ok,t82144_ok]
  decide +kernel
def t46351 : CertTree := (.conflictDup 3 5 5 7)
theorem t46351_ok : checkTreeNode 12 85 10 [1,2,0,8,6,5,9,0,7,0,4] [] [] t46351 = true := by
  decide +kernel
def t46350 : CertTree := (.conflictDup 1 3 4 6)
theorem t46350_ok : checkTreeNode 12 85 10 [1,2,9,8,6,5,0,0,7,0,4] [] [] t46350 = true := by
  decide +kernel
def t46349 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46349_ok : checkTreeNode 12 85 10 [1,2,0,8,6,5,0,0,7,0,4] [9] [] t46349 = true := by
  decide +kernel
def t46348 : CertTree := (.branch false t82137 [(2,t82138),(3,t82139),(6,t82140)])
theorem t46348_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,7,9,8,4] [] [] t46348 = true := by
  dsimp only [t46348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82137_ok,t82138_ok,t82139_ok,t82140_ok]
  decide +kernel
def t46347 : CertTree := (.branch false t82133 [(2,t82134),(3,t82135),(8,t82136)])
theorem t46347_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,9,7,0,8,4] [] [] t46347 = true := by
  dsimp only [t46347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82133_ok,t82134_ok,t82135_ok,t82136_ok]
  decide +kernel
def t46346 : CertTree := (.branch false t82129 [(2,t82130),(6,t82131),(8,t82132)])
theorem t46346_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,0,7,0,8,4] [] [] t46346 = true := by
  dsimp only [t46346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82129_ok,t82130_ok,t82131_ok,t82132_ok]
  decide +kernel
def t46345 : CertTree := (.conflictDup 0 3 9 11)
theorem t46345_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,0,7,0,8,4] [] [] t46345 = true := by
  decide +kernel
def t46344 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46344_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,7,0,8,4] [9] [] t46344 = true := by
  decide +kernel
def t46343 : CertTree := (.branch false t82125 [(2,t82126),(3,t82127),(6,t82128)])
theorem t46343_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,7,8,9,4] [] [] t46343 = true := by
  dsimp only [t46343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82125_ok,t82126_ok,t82127_ok,t82128_ok]
  decide +kernel
def t46342 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46342_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,9,7,8,0,4] [] [] t46342 = true := by
  decide +kernel
def t46341 : CertTree := (.conflictDup 3 5 7 9)
theorem t46341_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,0,7,8,0,4] [] [] t46341 = true := by
  decide +kernel
def t46340 : CertTree := (.conflictDup 1 3 4 6)
theorem t46340_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,0,7,8,0,4] [] [] t46340 = true := by
  decide +kernel
def t46339 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46339_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,0,7,8,0,4] [9] [] t46339 = true := by
  decide +kernel
def t46338 : CertTree := (.branch false t82121 [(2,t82122),(3,t82123),(7,t82124)])
theorem t46338_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,7,0,8,9,4] [] [] t46338 = true := by
  dsimp only [t46338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82121_ok,t82122_ok,t82123_ok,t82124_ok]
  decide +kernel
def t46337 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46337_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,7,9,8,0,4] [] [] t46337 = true := by
  decide +kernel
def t46336 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t46336_ok : checkTreeNode 12 85 10 [1,2,0,9,6,5,7,0,8,0,4] [] [] t46336 = true := by
  decide +kernel
def t46335 : CertTree := (.conflictDup 0 3 5 7)
theorem t46335_ok : checkTreeNode 12 85 10 [1,2,9,0,6,5,7,0,8,0,4] [] [] t46335 = true := by
  decide +kernel
def t46334 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46334_ok : checkTreeNode 12 85 10 [1,2,0,0,6,5,7,0,8,0,4] [9] [] t46334 = true := by
  decide +kernel
def t46333 : CertTree := (.branch false t82117 [(2,t82118),(6,t82119),(7,t82120)])
theorem t46333_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,0,9,8,4] [] [] t46333 = true := by
  dsimp only [t46333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82117_ok,t82118_ok,t82119_ok,t82120_ok]
  decide +kernel
def t46332 : CertTree := (.branch false t82113 [(2,t82114),(6,t82115),(8,t82116)])
theorem t46332_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,9,0,8,4] [] [] t46332 = true := by
  dsimp only [t46332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82113_ok,t82114_ok,t82115_ok,t82116_ok]
  decide +kernel
def t46331 : CertTree := (.dual 9997 [(833,p 0x2eb928389418420a34618830c2),(2500,p 0x264210)] [])
theorem t46331_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,9,0,0,8,4] [] [] t46331 = true := by
  decide +kernel
def t46330 : CertTree := (.conflictDup 0 3 9 11)
theorem t46330_ok : checkTreeNode 12 85 10 [1,2,9,7,6,5,0,0,0,8,4] [] [] t46330 = true := by
  decide +kernel
def t46329 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46329_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,0,0,8,4] [9] [] t46329 = true := by
  decide +kernel
def t46328 : CertTree := (.conflictDup 3 5 9 11)
theorem t46328_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,0,8,9,4] [] [] t46328 = true := by
  decide +kernel
def t46327 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t46327_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,9,8,0,4] [] [] t46327 = true := by
  decide +kernel
def t46326 : CertTree := (.dual 12 [(1,p 0xb96a4972907128309414420834618830c2)] [])
theorem t46326_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,9,0,8,0,4] [] [] t46326 = true := by
  decide +kernel
def t46325 : CertTree := (.conflictDup 1 3 4 6)
theorem t46325_ok : checkTreeNode 12 85 10 [1,2,9,7,6,5,0,0,8,0,4] [] [] t46325 = true := by
  decide +kernel
def t46324 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46324_ok : checkTreeNode 12 85 10 [1,2,0,7,6,5,0,0,8,0,4] [9] [] t46324 = true := by
  decide +kernel
def t23564 : CertTree := (.branch false t46364 [(2,t46365),(3,t46366),(6,t46367),(7,t46368)])
theorem t23564_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,0,7,8,4] [] [] t23564 = true := by
  dsimp only [t23564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46364_ok,t46365_ok,t46366_ok,t46367_ok,t46368_ok]
  decide +kernel
def t23563 : CertTree := (.branch false t46359 [(2,t46360),(3,t46361),(6,t46362),(9,t46363)])
theorem t23563_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,8,7,0,4] [] [] t23563 = true := by
  dsimp only [t23563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46359_ok,t46360_ok,t46361_ok,t46362_ok,t46363_ok]
  decide +kernel
def t23562 : CertTree := (.branch false t46354 [(2,t46355),(3,t46356),(7,t46357),(9,t46358)])
theorem t23562_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,8,0,7,0,4] [] [] t23562 = true := by
  dsimp only [t23562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46354_ok,t46355_ok,t46356_ok,t46357_ok,t46358_ok]
  decide +kernel
def t23561 : CertTree := (.branch false t46349 [(2,t46350),(6,t46351),(7,t46352),(9,t46353)])
theorem t23561_ok : checkTreeNode 12 85 9 [1,2,0,8,6,5,0,0,7,0,4] [] [] t23561 = true := by
  dsimp only [t23561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46349_ok,t46350_ok,t46351_ok,t46352_ok,t46353_ok]
  decide +kernel
def t23560 : CertTree := (.conflictDup 0 3 4 6)
theorem t23560_ok : checkTreeNode 12 85 9 [1,2,8,0,6,5,0,0,7,0,4] [] [] t23560 = true := by
  decide +kernel
def t23559 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t23559_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,0,7,0,4] [8] [] t23559 = true := by
  decide +kernel
def t23558 : CertTree := (.branch false t46344 [(2,t46345),(3,t46346),(6,t46347),(8,t46348)])
theorem t23558_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,7,0,8,4] [] [] t23558 = true := by
  dsimp only [t23558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46344_ok,t46345_ok,t46346_ok,t46347_ok,t46348_ok]
  decide +kernel
def t23557 : CertTree := (.branch false t46339 [(2,t46340),(3,t46341),(6,t46342),(9,t46343)])
theorem t23557_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,7,8,0,4] [] [] t23557 = true := by
  dsimp only [t23557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46339_ok,t46340_ok,t46341_ok,t46342_ok,t46343_ok]
  decide +kernel
def t23556 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23556_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,8,7,0,0,4] [] [] t23556 = true := by
  decide +kernel
def t23555 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t23555_ok : checkTreeNode 12 85 9 [1,2,0,8,6,5,0,7,0,0,4] [] [] t23555 = true := by
  decide +kernel
def t23554 : CertTree := (.conflictDup 0 3 4 6)
theorem t23554_ok : checkTreeNode 12 85 9 [1,2,8,0,6,5,0,7,0,0,4] [] [] t23554 = true := by
  decide +kernel
def t23553 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t23553_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,0,7,0,0,4] [8] [] t23553 = true := by
  decide +kernel
def t23552 : CertTree := (.conflictDup 5 7 9 11)
theorem t23552_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,7,0,0,8,4] [] [] t23552 = true := by
  decide +kernel
def t23551 : CertTree := (.branch false t46334 [(2,t46335),(3,t46336),(7,t46337),(9,t46338)])
theorem t23551_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,7,0,8,0,4] [] [] t23551 = true := by
  dsimp only [t23551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46334_ok,t46335_ok,t46336_ok,t46337_ok,t46338_ok]
  decide +kernel
def t23550 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23550_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,7,8,0,0,4] [] [] t23550 = true := by
  decide +kernel
def t23549 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23549_ok : checkTreeNode 12 85 9 [1,2,0,8,6,5,7,0,0,0,4] [] [] t23549 = true := by
  decide +kernel
def t23548 : CertTree := (.conflictDup 0 3 4 6)
theorem t23548_ok : checkTreeNode 12 85 9 [1,2,8,0,6,5,7,0,0,0,4] [] [] t23548 = true := by
  decide +kernel
def t23547 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23547_ok : checkTreeNode 12 85 9 [1,2,0,0,6,5,7,0,0,0,4] [8] [] t23547 = true := by
  decide +kernel
def t23546 : CertTree := (.branch false t46329 [(2,t46330),(6,t46331),(7,t46332),(8,t46333)])
theorem t23546_ok : checkTreeNode 12 85 9 [1,2,0,7,6,5,0,0,0,8,4] [] [] t23546 = true := by
  dsimp only [t23546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46329_ok,t46330_ok,t46331_ok,t46332_ok,t46333_ok]
  decide +kernel
def t23545 : CertTree := (.branch false t46324 [(2,t46325),(6,t46326),(7,t46327),(9,t46328)])
theorem t23545_ok : checkTreeNode 12 85 9 [1,2,0,7,6,5,0,0,8,0,4] [] [] t23545 = true := by
  dsimp only [t23545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46324_ok,t46325_ok,t46326_ok,t46327_ok,t46328_ok]
  decide +kernel
def t23544 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t23544_ok : checkTreeNode 12 85 9 [1,2,0,7,6,5,0,8,0,0,4] [] [] t23544 = true := by
  decide +kernel
def t23543 : CertTree := (.conflictDup 3 5 5 7)
theorem t23543_ok : checkTreeNode 12 85 9 [1,2,0,7,6,5,8,0,0,0,4] [] [] t23543 = true := by
  decide +kernel
def t23542 : CertTree := (.conflictDup 0 3 4 6)
theorem t23542_ok : checkTreeNode 12 85 9 [1,2,8,7,6,5,0,0,0,0,4] [] [] t23542 = true := by
  decide +kernel
def t23541 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t23541_ok : checkTreeNode 12 85 9 [1,2,0,7,6,5,0,0,0,0,4] [8] [] t23541 = true := by
  decide +kernel
def t11308 : CertTree := (.conflictDup 4 6 9 11)
theorem t11308_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,0,7,4] [] [] t11308 = true := by
  decide +kernel
def t11307 : CertTree := (.branch false t23559 [(2,t23560),(3,t23561),(6,t23562),(7,t23563),(9,t23564)])
theorem t11307_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,7,0,4] [] [] t11307 = true := by
  dsimp only [t11307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23559_ok,t23560_ok,t23561_ok,t23562_ok,t23563_ok,t23564_ok]
  decide +kernel
def t11306 : CertTree := (.branch false t23553 [(2,t23554),(3,t23555),(6,t23556),(8,t23557),(9,t23558)])
theorem t11306_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,7,0,0,4] [] [] t11306 = true := by
  dsimp only [t11306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23553_ok,t23554_ok,t23555_ok,t23556_ok,t23557_ok,t23558_ok]
  decide +kernel
def t11305 : CertTree := (.branch false t23547 [(2,t23548),(3,t23549),(7,t23550),(8,t23551),(9,t23552)])
theorem t11305_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,7,0,0,0,4] [] [] t11305 = true := by
  dsimp only [t11305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23547_ok,t23548_ok,t23549_ok,t23550_ok,t23551_ok,t23552_ok]
  decide +kernel
def t11304 : CertTree := (.branch false t23541 [(2,t23542),(6,t23543),(7,t23544),(8,t23545),(9,t23546)])
theorem t11304_ok : checkTreeNode 12 85 8 [1,2,0,7,6,5,0,0,0,0,4] [] [] t11304 = true := by
  dsimp only [t11304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23541_ok,t23542_ok,t23543_ok,t23544_ok,t23545_ok,t23546_ok]
  decide +kernel
def t11303 : CertTree := (.dual 20 [(1,p 0x2ebae992730839478c41862083102),(7,p 0x5d344739c2108),(4,p 0x9a239ce)] [])
theorem t11303_ok : checkTreeNode 12 85 8 [1,2,7,0,6,5,0,0,0,0,4] [] [] t11303 = true := by
  decide +kernel
def t11302 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t11302_ok : checkTreeNode 12 85 8 [1,2,0,0,6,5,0,0,0,0,4] [7] [] t11302 = true := by
  decide +kernel
def t4567 : CertTree := (.branch false t11302 [(2,t11303),(3,t11304),(6,t11305),(7,t11306),(8,t11307),(9,t11308)])
theorem t4567_ok : checkTreeNode 12 85 7 [1,2,0,0,6,5,0,0,0,0,4] [] [] t4567 = true := by
  dsimp only [t4567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11302_ok,t11303_ok,t11304_ok,t11305_ok,t11306_ok,t11307_ok,t11308_ok]
  decide +kernel
end Pure12L85
