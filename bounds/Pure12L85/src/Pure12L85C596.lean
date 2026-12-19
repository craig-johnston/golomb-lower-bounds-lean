import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209588 : CertTree := (.conflictDup 5 8 8 11)
theorem t209588_ok : checkTreeNode 12 85 16 [1,4,12,6,8,11,10,3,15,7,2] [] [] t209588 = true := by
  decide +kernel
def t209587 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209587_ok : checkTreeNode 12 85 16 [1,4,12,6,8,11,10,3,0,7,2] [15] [] t209587 = true := by
  decide +kernel
def t209586 : CertTree := (.conflictDup 4 6 7 11)
theorem t209586_ok : checkTreeNode 12 85 16 [1,4,0,6,7,15,11,3,9,8,2] [] [] t209586 = true := by
  decide +kernel
def t209585 : CertTree := (.conflictDup 1 3 8 11)
theorem t209585_ok : checkTreeNode 12 85 16 [1,4,15,6,7,0,11,3,9,8,2] [] [] t209585 = true := by
  decide +kernel
def t209584 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209584_ok : checkTreeNode 12 85 16 [1,4,0,6,7,0,11,3,9,8,2] [15] [] t209584 = true := by
  decide +kernel
def t209583 : CertTree := (.conflictDup 5 7 7 11)
theorem t209583_ok : checkTreeNode 12 85 16 [1,4,0,6,7,15,9,3,11,8,2] [] [] t209583 = true := by
  decide +kernel
def t209582 : CertTree := (.conflictDup 2 4 8 11)
theorem t209582_ok : checkTreeNode 12 85 16 [1,4,15,6,7,0,9,3,11,8,2] [] [] t209582 = true := by
  decide +kernel
def t209581 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209581_ok : checkTreeNode 12 85 16 [1,4,0,6,7,0,9,3,11,8,2] [15] [] t209581 = true := by
  decide +kernel
def t205907 : CertTree := (.branch false t209587 [(8,t209588)])
theorem t205907_ok : checkTreeNode 12 85 15 [1,4,12,6,8,11,10,3,0,7,2] [] [] t205907 = true := by
  dsimp only [t205907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209587_ok,t209588_ok]
  decide +kernel
def t205906 : CertTree := (.branch false t209584 [(2,t209585),(5,t209586)])
theorem t205906_ok : checkTreeNode 12 85 15 [1,4,0,6,7,0,11,3,9,8,2] [] [] t205906 = true := by
  dsimp only [t205906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209584_ok,t209585_ok,t209586_ok]
  decide +kernel
def t205905 : CertTree := (.conflictDup 6 8 8 10)
theorem t205905_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,14,3,9,8,2] [] [] t205905 = true := by
  decide +kernel
def t205904 : CertTree := (.conflictDup 0 3 8 11)
theorem t205904_ok : checkTreeNode 12 85 15 [1,4,14,6,7,11,0,3,9,8,2] [] [] t205904 = true := by
  decide +kernel
def t205903 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205903_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,0,3,9,8,2] [14] [] t205903 = true := by
  decide +kernel
def t205902 : CertTree := (.branch false t209581 [(2,t209582),(5,t209583)])
theorem t205902_ok : checkTreeNode 12 85 15 [1,4,0,6,7,0,9,3,11,8,2] [] [] t205902 = true := by
  dsimp only [t205902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209581_ok,t209582_ok,t209583_ok]
  decide +kernel
def t205901 : CertTree := (.conflictDup 3 6 8 11)
theorem t205901_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,9,3,14,8,2] [] [] t205901 = true := by
  decide +kernel
def t205900 : CertTree := (.conflictDup 2 4 5 7)
theorem t205900_ok : checkTreeNode 12 85 15 [1,4,14,6,7,11,9,3,0,8,2] [] [] t205900 = true := by
  decide +kernel
def t205899 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205899_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,9,3,0,8,2] [14] [] t205899 = true := by
  decide +kernel
def t205898 : CertTree := (.conflictDup 5 7 7 11)
theorem t205898_ok : checkTreeNode 12 85 15 [1,4,0,6,7,9,14,3,8,10,2] [] [] t205898 = true := by
  decide +kernel
def t205897 : CertTree := (.conflictDup 2 4 8 11)
theorem t205897_ok : checkTreeNode 12 85 15 [1,4,14,6,7,9,0,3,8,10,2] [] [] t205897 = true := by
  decide +kernel
def t205896 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205896_ok : checkTreeNode 12 85 15 [1,4,0,6,7,9,0,3,8,10,2] [14] [] t205896 = true := by
  decide +kernel
def t196094 : CertTree := (.conflictDup 5 7 8 11)
theorem t196094_ok : checkTreeNode 12 85 14 [1,4,0,6,10,13,8,3,12,7,2] [] [] t196094 = true := by
  decide +kernel
def t196093 : CertTree := (.conflictDup 2 4 8 10)
theorem t196093_ok : checkTreeNode 12 85 14 [1,4,13,6,10,0,8,3,12,7,2] [] [] t196093 = true := by
  decide +kernel
def t196092 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196092_ok : checkTreeNode 12 85 14 [1,4,0,6,10,0,8,3,12,7,2] [13] [] t196092 = true := by
  decide +kernel
def t196091 : CertTree := (.conflictDup 4 6 8 11)
theorem t196091_ok : checkTreeNode 12 85 14 [1,4,0,6,10,12,8,3,13,7,2] [] [] t196091 = true := by
  decide +kernel
def t196090 : CertTree := (.conflictDup 1 4 5 8)
theorem t196090_ok : checkTreeNode 12 85 14 [1,4,13,6,10,12,8,3,0,7,2] [] [] t196090 = true := by
  decide +kernel
def t196089 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196089_ok : checkTreeNode 12 85 14 [1,4,0,6,10,12,8,3,0,7,2] [13] [] t196089 = true := by
  decide +kernel
def t196088 : CertTree := (.conflictDup 1 4 8 10)
theorem t196088_ok : checkTreeNode 12 85 14 [1,4,10,6,12,0,8,3,13,7,2] [] [] t196088 = true := by
  decide +kernel
def t196087 : CertTree := (.conflictDup 0 4 5 7)
theorem t196087_ok : checkTreeNode 12 85 14 [1,4,10,6,12,13,8,3,0,7,2] [] [] t196087 = true := by
  decide +kernel
def t196086 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196086_ok : checkTreeNode 12 85 14 [1,4,10,6,12,0,8,3,0,7,2] [13] [] t196086 = true := by
  decide +kernel
def t196085 : CertTree := (.advance 3 5 t205907)
theorem t196085_ok : checkTreeNode 12 85 14 [1,4,12,6,8,11,10,3,0,7,2] [] [] t196085 = true := by
  dsimp only [t196085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205907_ok]
  decide +kernel
def t196084 : CertTree := (.conflictDup 4 6 7 11)
theorem t196084_ok : checkTreeNode 12 85 14 [1,4,0,6,8,13,12,3,7,9,2] [] [] t196084 = true := by
  decide +kernel
def t196083 : CertTree := (.conflictDup 0 3 8 11)
theorem t196083_ok : checkTreeNode 12 85 14 [1,4,13,6,8,0,12,3,7,9,2] [] [] t196083 = true := by
  decide +kernel
def t196082 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196082_ok : checkTreeNode 12 85 14 [1,4,0,6,8,0,12,3,7,9,2] [13] [] t196082 = true := by
  decide +kernel
def t196081 : CertTree := (.conflictDup 6 8 8 10)
theorem t196081_ok : checkTreeNode 12 85 14 [1,4,0,6,8,12,13,3,7,9,2] [] [] t196081 = true := by
  decide +kernel
def t196080 : CertTree := (.conflictDup 0 3 8 11)
theorem t196080_ok : checkTreeNode 12 85 14 [1,4,13,6,8,12,0,3,7,9,2] [] [] t196080 = true := by
  decide +kernel
def t196079 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196079_ok : checkTreeNode 12 85 14 [1,4,0,6,8,12,0,3,7,9,2] [13] [] t196079 = true := by
  decide +kernel
def t196078 : CertTree := (.conflictDup 3 6 7 10)
theorem t196078_ok : checkTreeNode 12 85 14 [1,4,0,6,11,7,9,3,13,8,2] [] [] t196078 = true := by
  decide +kernel
def t196077 : CertTree := (.conflictDup 2 4 5 8)
theorem t196077_ok : checkTreeNode 12 85 14 [1,4,13,6,11,7,9,3,0,8,2] [] [] t196077 = true := by
  decide +kernel
def t196076 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196076_ok : checkTreeNode 12 85 14 [1,4,0,6,11,7,9,3,0,8,2] [13] [] t196076 = true := by
  decide +kernel
def t196075 : CertTree := (.conflictDup 5 7 8 11)
theorem t196075_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,13,3,8,10,2] [] [] t196075 = true := by
  decide +kernel
def t196074 : CertTree := (.conflictDup 0 3 8 10)
theorem t196074_ok : checkTreeNode 12 85 14 [1,4,13,6,9,7,0,3,8,10,2] [] [] t196074 = true := by
  decide +kernel
def t196073 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196073_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,0,3,8,10,2] [13] [] t196073 = true := by
  decide +kernel
def t196072 : CertTree := (.advance 6 8 t205906)
theorem t196072_ok : checkTreeNode 12 85 14 [1,4,0,6,7,0,11,3,9,8,2] [] [] t196072 = true := by
  dsimp only [t196072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205906_ok]
  decide +kernel
def t196071 : CertTree := (.branch false t205903 [(2,t205904),(6,t205905)])
theorem t196071_ok : checkTreeNode 12 85 14 [1,4,0,6,7,11,0,3,9,8,2] [] [] t196071 = true := by
  dsimp only [t196071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205903_ok,t205904_ok,t205905_ok]
  decide +kernel
def t196070 : CertTree := (.advance 7 9 t205902)
theorem t196070_ok : checkTreeNode 12 85 14 [1,4,0,6,7,0,9,3,11,8,2] [] [] t196070 = true := by
  dsimp only [t196070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205902_ok]
  decide +kernel
def t196069 : CertTree := (.branch false t205899 [(2,t205900),(8,t205901)])
theorem t196069_ok : checkTreeNode 12 85 14 [1,4,0,6,7,11,9,3,0,8,2] [] [] t196069 = true := by
  dsimp only [t196069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205899_ok,t205900_ok,t205901_ok]
  decide +kernel
def t196068 : CertTree := (.branch false t205896 [(2,t205897),(6,t205898)])
theorem t196068_ok : checkTreeNode 12 85 14 [1,4,0,6,7,9,0,3,8,10,2] [] [] t196068 = true := by
  dsimp only [t196068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205896_ok,t205897_ok,t205898_ok]
  decide +kernel
def t175775 : CertTree := (.conflictDup 5 8 8 11)
theorem t175775_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,8,3,12,7,2] [] [] t175775 = true := by
  decide +kernel
def t175774 : CertTree := (.conflictDup 3 5 5 7)
theorem t175774_ok : checkTreeNode 12 85 13 [1,4,0,6,12,10,8,3,0,7,2] [] [] t175774 = true := by
  decide +kernel
def t175773 : CertTree := (.conflictDup 2 4 5 7)
theorem t175773_ok : checkTreeNode 12 85 13 [1,4,12,6,0,10,8,3,0,7,2] [] [] t175773 = true := by
  decide +kernel
def t175772 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175772_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,8,3,0,7,2] [12] [] t175772 = true := by
  decide +kernel
def t175771 : CertTree := (.branch false t196092 [(2,t196093),(5,t196094)])
theorem t175771_ok : checkTreeNode 12 85 13 [1,4,0,6,10,0,8,3,12,7,2] [] [] t175771 = true := by
  dsimp only [t175771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196092_ok,t196093_ok,t196094_ok]
  decide +kernel
def t175770 : CertTree := (.branch false t196089 [(2,t196090),(8,t196091)])
theorem t175770_ok : checkTreeNode 12 85 13 [1,4,0,6,10,12,8,3,0,7,2] [] [] t175770 = true := by
  dsimp only [t175770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196089_ok,t196090_ok,t196091_ok]
  decide +kernel
def t175769 : CertTree := (.conflictDup 1 3 3 5)
theorem t175769_ok : checkTreeNode 12 85 13 [1,4,12,6,10,0,8,3,0,7,2] [] [] t175769 = true := by
  decide +kernel
def t175768 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175768_ok : checkTreeNode 12 85 13 [1,4,0,6,10,0,8,3,0,7,2] [12] [] t175768 = true := by
  decide +kernel
def t175767 : CertTree := (.conflictDup 0 4 8 11)
theorem t175767_ok : checkTreeNode 12 85 13 [1,4,10,6,0,0,8,3,12,7,2] [] [] t175767 = true := by
  decide +kernel
def t175766 : CertTree := (.conflictDup 1 4 5 7)
theorem t175766_ok : checkTreeNode 12 85 13 [1,4,10,6,0,12,8,3,0,7,2] [] [] t175766 = true := by
  decide +kernel
def t175765 : CertTree := (.branch false t196086 [(5,t196087),(8,t196088)])
theorem t175765_ok : checkTreeNode 12 85 13 [1,4,10,6,12,0,8,3,0,7,2] [] [] t175765 = true := by
  dsimp only [t175765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196086_ok,t196087_ok,t196088_ok]
  decide +kernel
def t175764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175764_ok : checkTreeNode 12 85 13 [1,4,10,6,0,0,8,3,0,7,2] [12] [] t175764 = true := by
  decide +kernel
def t175763 : CertTree := (.conflictDup 5 8 8 11)
theorem t175763_ok : checkTreeNode 12 85 13 [1,4,0,6,11,8,10,3,12,7,2] [] [] t175763 = true := by
  decide +kernel
def t175762 : CertTree := (.conflictDup 2 4 5 7)
theorem t175762_ok : checkTreeNode 12 85 13 [1,4,12,6,11,8,10,3,0,7,2] [] [] t175762 = true := by
  decide +kernel
def t175761 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175761_ok : checkTreeNode 12 85 13 [1,4,0,6,11,8,10,3,0,7,2] [12] [] t175761 = true := by
  decide +kernel
def t175760 : CertTree := (.conflictDup 5 7 8 10)
theorem t175760_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,11,3,12,7,2] [] [] t175760 = true := by
  decide +kernel
def t175759 : CertTree := (.conflictDup 1 4 5 8)
theorem t175759_ok : checkTreeNode 12 85 13 [1,4,12,6,10,8,11,3,0,7,2] [] [] t175759 = true := by
  decide +kernel
def t175758 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175758_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,11,3,0,7,2] [12] [] t175758 = true := by
  decide +kernel
def t175757 : CertTree := (.conflictDup 0 4 8 11)
theorem t175757_ok : checkTreeNode 12 85 13 [1,4,10,6,11,8,0,3,12,7,2] [] [] t175757 = true := by
  decide +kernel
def t175756 : CertTree := (.conflictDup 0 3 6 8)
theorem t175756_ok : checkTreeNode 12 85 13 [1,4,10,6,11,8,12,3,0,7,2] [] [] t175756 = true := by
  decide +kernel
def t175755 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175755_ok : checkTreeNode 12 85 13 [1,4,10,6,11,8,0,3,0,7,2] [12] [] t175755 = true := by
  decide +kernel
def t175754 : CertTree := (.conflictDup 5 7 8 11)
theorem t175754_ok : checkTreeNode 12 85 13 [1,4,0,6,8,11,10,3,12,7,2] [] [] t175754 = true := by
  decide +kernel
def t175753 : CertTree := (.advance 6 8 t196085)
theorem t175753_ok : checkTreeNode 12 85 13 [1,4,12,6,8,11,10,3,0,7,2] [] [] t175753 = true := by
  dsimp only [t175753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196085_ok]
  decide +kernel
def t175752 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175752_ok : checkTreeNode 12 85 13 [1,4,0,6,8,11,10,3,0,7,2] [12] [] t175752 = true := by
  decide +kernel
def t175751 : CertTree := (.conflictDup 1 4 8 11)
theorem t175751_ok : checkTreeNode 12 85 13 [1,4,11,6,8,0,10,3,12,7,2] [] [] t175751 = true := by
  decide +kernel
def t175750 : CertTree := (.conflictDup 2 5 5 8)
theorem t175750_ok : checkTreeNode 12 85 13 [1,4,11,6,8,12,10,3,0,7,2] [] [] t175750 = true := by
  decide +kernel
def t175749 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t175749_ok : checkTreeNode 12 85 13 [1,4,11,6,8,0,10,3,0,7,2] [12] [] t175749 = true := by
  decide +kernel
def t175748 : CertTree := (.branch false t196082 [(2,t196083),(5,t196084)])
theorem t175748_ok : checkTreeNode 12 85 13 [1,4,0,6,8,0,12,3,7,9,2] [] [] t175748 = true := by
  dsimp only [t175748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196082_ok,t196083_ok,t196084_ok]
  decide +kernel
def t175747 : CertTree := (.branch false t196079 [(2,t196080),(6,t196081)])
theorem t175747_ok : checkTreeNode 12 85 13 [1,4,0,6,8,12,0,3,7,9,2] [] [] t175747 = true := by
  dsimp only [t175747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196079_ok,t196080_ok,t196081_ok]
  decide +kernel
def t175746 : CertTree := (.conflictDup 2 4 8 11)
theorem t175746_ok : checkTreeNode 12 85 13 [1,4,12,6,8,0,0,3,7,9,2] [] [] t175746 = true := by
  decide +kernel
def t175745 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t175745_ok : checkTreeNode 12 85 13 [1,4,0,6,8,0,0,3,7,9,2] [12] [] t175745 = true := by
  decide +kernel
def t175744 : CertTree := (.conflictDup 5 7 7 9)
theorem t175744_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,7,3,12,9,2] [] [] t175744 = true := by
  decide +kernel
def t175743 : CertTree := (.conflictDup 3 5 5 8)
theorem t175743_ok : checkTreeNode 12 85 13 [1,4,0,6,12,8,7,3,0,9,2] [] [] t175743 = true := by
  decide +kernel
def t175742 : CertTree := (.conflictDup 2 4 5 8)
theorem t175742_ok : checkTreeNode 12 85 13 [1,4,12,6,0,8,7,3,0,9,2] [] [] t175742 = true := by
  decide +kernel
def t175741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175741_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,7,3,0,9,2] [12] [] t175741 = true := by
  decide +kernel
def t175740 : CertTree := (.branch false t196076 [(2,t196077),(8,t196078)])
theorem t175740_ok : checkTreeNode 12 85 13 [1,4,0,6,11,7,9,3,0,8,2] [] [] t175740 = true := by
  dsimp only [t175740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196076_ok,t196077_ok,t196078_ok]
  decide +kernel
def t175739 : CertTree := (.conflictDup 3 6 8 11)
theorem t175739_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,11,3,12,8,2] [] [] t175739 = true := by
  decide +kernel
def t175738 : CertTree := (.conflictDup 2 4 5 7)
theorem t175738_ok : checkTreeNode 12 85 13 [1,4,12,6,9,7,11,3,0,8,2] [] [] t175738 = true := by
  decide +kernel
def t175737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175737_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,11,3,0,8,2] [12] [] t175737 = true := by
  decide +kernel
def t175736 : CertTree := (.branch false t196073 [(2,t196074),(6,t196075)])
theorem t175736_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,3,8,10,2] [] [] t175736 = true := by
  dsimp only [t175736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196073_ok,t196074_ok,t196075_ok]
  decide +kernel
def t175735 : CertTree := (.advance 3 5 t196072)
theorem t175735_ok : checkTreeNode 12 85 13 [1,4,0,6,7,0,11,3,9,8,2] [] [] t175735 = true := by
  dsimp only [t175735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196072_ok]
  decide +kernel
def t175734 : CertTree := (.advance 3 5 t196071)
theorem t175734_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,0,3,9,8,2] [] [] t175734 = true := by
  dsimp only [t175734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196071_ok]
  decide +kernel
def t175733 : CertTree := (.advance 3 5 t196070)
theorem t175733_ok : checkTreeNode 12 85 13 [1,4,0,6,7,0,9,3,11,8,2] [] [] t175733 = true := by
  dsimp only [t175733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196070_ok]
  decide +kernel
def t175732 : CertTree := (.advance 3 5 t196069)
theorem t175732_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,9,3,0,8,2] [] [] t175732 = true := by
  dsimp only [t175732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196069_ok]
  decide +kernel
def t175731 : CertTree := (.conflictDup 3 6 8 11)
theorem t175731_ok : checkTreeNode 12 85 13 [1,4,0,6,7,9,11,3,12,8,2] [] [] t175731 = true := by
  decide +kernel
def t175730 : CertTree := (.conflictDup 0 4 5 8)
theorem t175730_ok : checkTreeNode 12 85 13 [1,4,12,6,7,9,11,3,0,8,2] [] [] t175730 = true := by
  decide +kernel
def t175729 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175729_ok : checkTreeNode 12 85 13 [1,4,0,6,7,9,11,3,0,8,2] [12] [] t175729 = true := by
  decide +kernel
def t175728 : CertTree := (.advance 3 5 t196068)
theorem t175728_ok : checkTreeNode 12 85 13 [1,4,0,6,7,9,0,3,8,10,2] [] [] t175728 = true := by
  dsimp only [t175728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196068_ok]
  decide +kernel
def t142103 : CertTree := (.branch false t175772 [(2,t175773),(4,t175774),(8,t175775)])
theorem t142103_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,8,3,0,7,2] [] [] t142103 = true := by
  dsimp only [t142103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175772_ok,t175773_ok,t175774_ok,t175775_ok]
  decide +kernel
def t142102 : CertTree := (.branch false t175768 [(2,t175769),(5,t175770),(8,t175771)])
theorem t142102_ok : checkTreeNode 12 85 12 [1,4,0,6,10,0,8,3,0,7,2] [] [] t142102 = true := by
  dsimp only [t142102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175768_ok,t175769_ok,t175770_ok,t175771_ok]
  decide +kernel
def t142101 : CertTree := (.branch false t175764 [(4,t175765),(5,t175766),(8,t175767)])
theorem t142101_ok : checkTreeNode 12 85 12 [1,4,10,6,0,0,8,3,0,7,2] [] [] t142101 = true := by
  dsimp only [t142101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175764_ok,t175765_ok,t175766_ok,t175767_ok]
  decide +kernel
def t142100 : CertTree := (.conflictDup 5 7 8 11)
theorem t142100_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,11,3,10,7,2] [] [] t142100 = true := by
  decide +kernel
def t142099 : CertTree := (.conflictDup 4 6 8 11)
theorem t142099_ok : checkTreeNode 12 85 12 [1,4,0,6,11,8,0,3,10,7,2] [] [] t142099 = true := by
  decide +kernel
def t142098 : CertTree := (.conflictDup 2 4 8 10)
theorem t142098_ok : checkTreeNode 12 85 12 [1,4,11,6,0,8,0,3,10,7,2] [] [] t142098 = true := by
  decide +kernel
def t142097 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142097_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,0,3,10,7,2] [11] [] t142097 = true := by
  decide +kernel
def t142096 : CertTree := (.conflictDup 5 7 8 10)
theorem t142096_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,10,3,11,7,2] [] [] t142096 = true := by
  decide +kernel
def t142095 : CertTree := (.branch false t175761 [(2,t175762),(8,t175763)])
theorem t142095_ok : checkTreeNode 12 85 12 [1,4,0,6,11,8,10,3,0,7,2] [] [] t142095 = true := by
  dsimp only [t142095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175761_ok,t175762_ok,t175763_ok]
  decide +kernel
def t142094 : CertTree := (.conflictDup 1 4 5 8)
theorem t142094_ok : checkTreeNode 12 85 12 [1,4,11,6,0,8,10,3,0,7,2] [] [] t142094 = true := by
  decide +kernel
def t142093 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142093_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,10,3,0,7,2] [11] [] t142093 = true := by
  decide +kernel
def t142092 : CertTree := (.conflictDup 4 6 8 10)
theorem t142092_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,0,3,11,7,2] [] [] t142092 = true := by
  decide +kernel
def t142091 : CertTree := (.branch false t175758 [(2,t175759),(8,t175760)])
theorem t142091_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,11,3,0,7,2] [] [] t142091 = true := by
  dsimp only [t142091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175758_ok,t175759_ok,t175760_ok]
  decide +kernel
def t142090 : CertTree := (.conflictDup 0 3 3 5)
theorem t142090_ok : checkTreeNode 12 85 12 [1,4,11,6,10,8,0,3,0,7,2] [] [] t142090 = true := by
  decide +kernel
def t142089 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142089_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,0,3,0,7,2] [11] [] t142089 = true := by
  decide +kernel
def t142088 : CertTree := (.conflictDup 1 4 8 11)
theorem t142088_ok : checkTreeNode 12 85 12 [1,4,10,6,0,8,0,3,11,7,2] [] [] t142088 = true := by
  decide +kernel
def t142087 : CertTree := (.conflictDup 1 3 6 8)
theorem t142087_ok : checkTreeNode 12 85 12 [1,4,10,6,0,8,11,3,0,7,2] [] [] t142087 = true := by
  decide +kernel
def t142086 : CertTree := (.branch false t175755 [(6,t175756),(8,t175757)])
theorem t142086_ok : checkTreeNode 12 85 12 [1,4,10,6,11,8,0,3,0,7,2] [] [] t142086 = true := by
  dsimp only [t142086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175755_ok,t175756_ok,t175757_ok]
  decide +kernel
def t142085 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142085_ok : checkTreeNode 12 85 12 [1,4,10,6,0,8,0,3,0,7,2] [11] [] t142085 = true := by
  decide +kernel
def t142084 : CertTree := (.conflictDup 3 5 6 8)
theorem t142084_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,11,3,10,7,2] [] [] t142084 = true := by
  decide +kernel
def t142083 : CertTree := (.conflictDup 4 6 8 11)
theorem t142083_ok : checkTreeNode 12 85 12 [1,4,0,6,8,11,0,3,10,7,2] [] [] t142083 = true := by
  decide +kernel
def t142082 : CertTree := (.conflictDup 2 4 8 10)
theorem t142082_ok : checkTreeNode 12 85 12 [1,4,11,6,8,0,0,3,10,7,2] [] [] t142082 = true := by
  decide +kernel
def t142081 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142081_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,0,3,10,7,2] [11] [] t142081 = true := by
  decide +kernel
def t142080 : CertTree := (.conflictDup 3 5 7 9)
theorem t142080_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,10,3,11,7,2] [] [] t142080 = true := by
  decide +kernel
def t142079 : CertTree := (.branch false t175752 [(2,t175753),(8,t175754)])
theorem t142079_ok : checkTreeNode 12 85 12 [1,4,0,6,8,11,10,3,0,7,2] [] [] t142079 = true := by
  dsimp only [t142079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175752_ok,t175753_ok,t175754_ok]
  decide +kernel
def t142078 : CertTree := (.branch false t175749 [(5,t175750),(8,t175751)])
theorem t142078_ok : checkTreeNode 12 85 12 [1,4,11,6,8,0,10,3,0,7,2] [] [] t142078 = true := by
  dsimp only [t142078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175749_ok,t175750_ok,t175751_ok]
  decide +kernel
def t142077 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142077_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,10,3,0,7,2] [11] [] t142077 = true := by
  decide +kernel
def t142076 : CertTree := (.conflictDup 4 6 8 10)
theorem t142076_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,0,3,11,7,2] [] [] t142076 = true := by
  decide +kernel
def t142075 : CertTree := (.conflictDup 3 5 6 8)
theorem t142075_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,11,3,0,7,2] [] [] t142075 = true := by
  decide +kernel
def t142074 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t142074_ok : checkTreeNode 12 85 12 [1,4,11,6,8,10,0,3,0,7,2] [] [] t142074 = true := by
  decide +kernel
def t142073 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142073_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,0,3,0,7,2] [11] [] t142073 = true := by
  decide +kernel
def t142072 : CertTree := (.conflictDup 3 6 7 11)
theorem t142072_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,3,7,11,2] [] [] t142072 = true := by
  decide +kernel
def t142071 : CertTree := (.dual 10002 [(714,p 0xb96a48b5205a8e2c418820c2),(715,p 0x5cb5245a9024418820c2)] [])
theorem t142071_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,11,3,7,0,2] [] [] t142071 = true := by
  decide +kernel
def t142070 : CertTree := (.conflictDup 2 4 4 6)
theorem t142070_ok : checkTreeNode 12 85 12 [1,4,11,6,9,8,0,3,7,0,2] [] [] t142070 = true := by
  decide +kernel
def t142069 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142069_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,3,7,0,2] [11] [] t142069 = true := by
  decide +kernel
def t142068 : CertTree := (.branch false t175745 [(2,t175746),(5,t175747),(6,t175748)])
theorem t142068_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,0,3,7,9,2] [] [] t142068 = true := by
  dsimp only [t142068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175745_ok,t175746_ok,t175747_ok,t175748_ok]
  decide +kernel
def t142067 : CertTree := (.conflictDup 3 6 7 11)
theorem t142067_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,3,7,11,2] [] [] t142067 = true := by
  decide +kernel
def t142066 : CertTree := (.conflictDup 3 5 6 8)
theorem t142066_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,11,3,7,0,2] [] [] t142066 = true := by
  decide +kernel
def t142065 : CertTree := (.conflictDup 2 4 4 6)
theorem t142065_ok : checkTreeNode 12 85 12 [1,4,11,6,8,9,0,3,7,0,2] [] [] t142065 = true := by
  decide +kernel
def t142064 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142064_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,3,7,0,2] [11] [] t142064 = true := by
  decide +kernel
def t142063 : CertTree := (.branch false t175741 [(2,t175742),(4,t175743),(8,t175744)])
theorem t142063_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,7,3,0,9,2] [] [] t142063 = true := by
  dsimp only [t142063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175741_ok,t175742_ok,t175743_ok,t175744_ok]
  decide +kernel
def t142062 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t142062_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,11,3,9,8,2] [] [] t142062 = true := by
  decide +kernel
def t142061 : CertTree := (.conflictDup 3 5 8 10)
theorem t142061_ok : checkTreeNode 12 85 12 [1,4,0,6,11,7,0,3,9,8,2] [] [] t142061 = true := by
  decide +kernel
def t142060 : CertTree := (.conflictDup 2 4 8 10)
theorem t142060_ok : checkTreeNode 12 85 12 [1,4,11,6,0,7,0,3,9,8,2] [] [] t142060 = true := by
  decide +kernel
def t142059 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142059_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,0,3,9,8,2] [11] [] t142059 = true := by
  decide +kernel
def t142058 : CertTree := (.conflictDup 5 8 8 10)
theorem t142058_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,9,3,11,8,2] [] [] t142058 = true := by
  decide +kernel
def t142057 : CertTree := (.advance 6 8 t175740)
theorem t142057_ok : checkTreeNode 12 85 12 [1,4,0,6,11,7,9,3,0,8,2] [] [] t142057 = true := by
  dsimp only [t142057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175740_ok]
  decide +kernel
def t142056 : CertTree := (.conflictDup 0 3 5 7)
theorem t142056_ok : checkTreeNode 12 85 12 [1,4,11,6,0,7,9,3,0,8,2] [] [] t142056 = true := by
  decide +kernel
def t142055 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142055_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,9,3,0,8,2] [11] [] t142055 = true := by
  decide +kernel
def t142054 : CertTree := (.conflictDup 3 6 7 10)
theorem t142054_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,3,11,8,2] [] [] t142054 = true := by
  decide +kernel
def t142053 : CertTree := (.branch false t175737 [(2,t175738),(8,t175739)])
theorem t142053_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,11,3,0,8,2] [] [] t142053 = true := by
  dsimp only [t142053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175737_ok,t175738_ok,t175739_ok]
  decide +kernel
def t142052 : CertTree := (.conflictDup 0 3 4 6)
theorem t142052_ok : checkTreeNode 12 85 12 [1,4,11,6,9,7,0,3,0,8,2] [] [] t142052 = true := by
  decide +kernel
def t142051 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142051_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,3,0,8,2] [11] [] t142051 = true := by
  decide +kernel
def t142050 : CertTree := (.conflictDup 1 4 8 10)
theorem t142050_ok : checkTreeNode 12 85 12 [1,4,9,6,0,7,0,3,11,8,2] [] [] t142050 = true := by
  decide +kernel
def t142049 : CertTree := (.conflictDup 0 3 6 8)
theorem t142049_ok : checkTreeNode 12 85 12 [1,4,9,6,0,7,11,3,0,8,2] [] [] t142049 = true := by
  decide +kernel
def t142048 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142048_ok : checkTreeNode 12 85 12 [1,4,9,6,11,7,0,3,0,8,2] [] [] t142048 = true := by
  decide +kernel
def t142047 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142047_ok : checkTreeNode 12 85 12 [1,4,9,6,0,7,0,3,0,8,2] [11] [] t142047 = true := by
  decide +kernel
def t142046 : CertTree := (.advance 9 11 t175736)
theorem t142046_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,3,8,10,2] [] [] t142046 = true := by
  dsimp only [t142046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175736_ok]
  decide +kernel
def t142045 : CertTree := (.advance 7 9 t175735)
theorem t142045_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,11,3,9,8,2] [] [] t142045 = true := by
  dsimp only [t142045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175735_ok]
  decide +kernel
def t142044 : CertTree := (.advance 7 9 t175734)
theorem t142044_ok : checkTreeNode 12 85 12 [1,4,0,6,7,11,0,3,9,8,2] [] [] t142044 = true := by
  dsimp only [t142044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175734_ok]
  decide +kernel
def t142043 : CertTree := (.conflictDup 2 4 8 10)
theorem t142043_ok : checkTreeNode 12 85 12 [1,4,11,6,7,0,0,3,9,8,2] [] [] t142043 = true := by
  decide +kernel
def t142042 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142042_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,0,3,9,8,2] [11] [] t142042 = true := by
  decide +kernel
def t142041 : CertTree := (.advance 6 8 t175733)
theorem t142041_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,9,3,11,8,2] [] [] t142041 = true := by
  dsimp only [t142041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175733_ok]
  decide +kernel
def t142040 : CertTree := (.advance 6 8 t175732)
theorem t142040_ok : checkTreeNode 12 85 12 [1,4,0,6,7,11,9,3,0,8,2] [] [] t142040 = true := by
  dsimp only [t142040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175732_ok]
  decide +kernel
def t142039 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t142039_ok : checkTreeNode 12 85 12 [1,4,11,6,7,0,9,3,0,8,2] [] [] t142039 = true := by
  decide +kernel
def t142038 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142038_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,9,3,0,8,2] [11] [] t142038 = true := by
  decide +kernel
def t142037 : CertTree := (.conflictDup 3 6 7 10)
theorem t142037_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,3,11,8,2] [] [] t142037 = true := by
  decide +kernel
def t142036 : CertTree := (.branch false t175729 [(2,t175730),(8,t175731)])
theorem t142036_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,11,3,0,8,2] [] [] t142036 = true := by
  dsimp only [t142036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175729_ok,t175730_ok,t175731_ok]
  decide +kernel
def t142035 : CertTree := (.conflictDup 0 3 4 6)
theorem t142035_ok : checkTreeNode 12 85 12 [1,4,11,6,7,9,0,3,0,8,2] [] [] t142035 = true := by
  decide +kernel
def t142034 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142034_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,3,0,8,2] [11] [] t142034 = true := by
  decide +kernel
def t142033 : CertTree := (.advance 9 11 t175728)
theorem t142033_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,3,8,10,2] [] [] t142033 = true := by
  dsimp only [t142033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175728_ok]
  decide +kernel
def t103148 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t103148_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,8,3,10,7,2] [] [] t103148 = true := by
  decide +kernel
def t103147 : CertTree := (.advance 6 8 t142103)
theorem t103147_ok : checkTreeNode 12 85 11 [1,4,0,6,0,10,8,3,0,7,2] [] [] t103147 = true := by
  dsimp only [t103147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142103_ok]
  decide +kernel
def t103146 : CertTree := (.advance 6 8 t142102)
theorem t103146_ok : checkTreeNode 12 85 11 [1,4,0,6,10,0,8,3,0,7,2] [] [] t103146 = true := by
  dsimp only [t103146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142102_ok]
  decide +kernel
def t103145 : CertTree := (.advance 6 8 t142101)
theorem t103145_ok : checkTreeNode 12 85 11 [1,4,10,6,0,0,8,3,0,7,2] [] [] t103145 = true := by
  dsimp only [t103145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142101_ok]
  decide +kernel
def t103144 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103144_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,8,3,0,7,2] [10] [] t103144 = true := by
  decide +kernel
def t103143 : CertTree := (.branch false t142097 [(2,t142098),(4,t142099),(6,t142100)])
theorem t103143_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,0,3,10,7,2] [] [] t103143 = true := by
  dsimp only [t103143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142097_ok,t142098_ok,t142099_ok,t142100_ok]
  decide +kernel
def t103142 : CertTree := (.branch false t142093 [(2,t142094),(4,t142095),(8,t142096)])
theorem t103142_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,10,3,0,7,2] [] [] t103142 = true := by
  dsimp only [t103142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142093_ok,t142094_ok,t142095_ok,t142096_ok]
  decide +kernel
def t103141 : CertTree := (.branch false t142089 [(2,t142090),(6,t142091),(8,t142092)])
theorem t103141_ok : checkTreeNode 12 85 11 [1,4,0,6,10,8,0,3,0,7,2] [] [] t103141 = true := by
  dsimp only [t103141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142089_ok,t142090_ok,t142091_ok,t142092_ok]
  decide +kernel
def t103140 : CertTree := (.branch false t142085 [(4,t142086),(6,t142087),(8,t142088)])
theorem t103140_ok : checkTreeNode 12 85 11 [1,4,10,6,0,8,0,3,0,7,2] [] [] t103140 = true := by
  dsimp only [t103140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142085_ok,t142086_ok,t142087_ok,t142088_ok]
  decide +kernel
def t103139 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103139_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,0,3,0,7,2] [10] [] t103139 = true := by
  decide +kernel
def t103138 : CertTree := (.branch false t142081 [(2,t142082),(5,t142083),(6,t142084)])
theorem t103138_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,3,10,7,2] [] [] t103138 = true := by
  dsimp only [t103138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142081_ok,t142082_ok,t142083_ok,t142084_ok]
  decide +kernel
def t103137 : CertTree := (.branch false t142077 [(2,t142078),(5,t142079),(8,t142080)])
theorem t103137_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,10,3,0,7,2] [] [] t103137 = true := by
  dsimp only [t103137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142077_ok,t142078_ok,t142079_ok,t142080_ok]
  decide +kernel
def t103136 : CertTree := (.branch false t142073 [(2,t142074),(6,t142075),(8,t142076)])
theorem t103136_ok : checkTreeNode 12 85 11 [1,4,0,6,8,10,0,3,0,7,2] [] [] t103136 = true := by
  dsimp only [t103136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142073_ok,t142074_ok,t142075_ok,t142076_ok]
  decide +kernel
def t103135 : CertTree := (.conflictDup 1 3 3 5)
theorem t103135_ok : checkTreeNode 12 85 11 [1,4,10,6,8,0,0,3,0,7,2] [] [] t103135 = true := by
  decide +kernel
def t103134 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103134_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,3,0,7,2] [10] [] t103134 = true := by
  decide +kernel
def t103133 : CertTree := (.branch false t142069 [(2,t142070),(6,t142071),(9,t142072)])
theorem t103133_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,0,3,7,0,2] [] [] t103133 = true := by
  dsimp only [t103133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142069_ok,t142070_ok,t142071_ok,t142072_ok]
  decide +kernel
def t103132 : CertTree := (.advance 9 11 t142068)
theorem t103132_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,3,7,9,2] [] [] t103132 = true := by
  dsimp only [t103132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142068_ok]
  decide +kernel
def t103131 : CertTree := (.branch false t142064 [(2,t142065),(6,t142066),(9,t142067)])
theorem t103131_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,0,3,7,0,2] [] [] t103131 = true := by
  dsimp only [t103131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142064_ok,t142065_ok,t142066_ok,t142067_ok]
  decide +kernel
def t103130 : CertTree := (.advance 9 11 t142063)
theorem t103130_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,3,0,9,2] [] [] t103130 = true := by
  dsimp only [t103130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142063_ok]
  decide +kernel
def t103129 : CertTree := (.branch false t142059 [(2,t142060),(4,t142061),(6,t142062)])
theorem t103129_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,0,3,9,8,2] [] [] t103129 = true := by
  dsimp only [t103129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142059_ok,t142060_ok,t142061_ok,t142062_ok]
  decide +kernel
def t103128 : CertTree := (.branch false t142055 [(2,t142056),(4,t142057),(8,t142058)])
theorem t103128_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,9,3,0,8,2] [] [] t103128 = true := by
  dsimp only [t103128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142055_ok,t142056_ok,t142057_ok,t142058_ok]
  decide +kernel
def t103127 : CertTree := (.branch false t142051 [(2,t142052),(6,t142053),(8,t142054)])
theorem t103127_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,3,0,8,2] [] [] t103127 = true := by
  dsimp only [t103127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142051_ok,t142052_ok,t142053_ok,t142054_ok]
  decide +kernel
def t103126 : CertTree := (.branch false t142047 [(4,t142048),(6,t142049),(8,t142050)])
theorem t103126_ok : checkTreeNode 12 85 11 [1,4,9,6,0,7,0,3,0,8,2] [] [] t103126 = true := by
  dsimp only [t103126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142047_ok,t142048_ok,t142049_ok,t142050_ok]
  decide +kernel
def t103125 : CertTree := (.advance 7 9 t142046)
theorem t103125_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,3,8,10,2] [] [] t103125 = true := by
  dsimp only [t103125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142046_ok]
  decide +kernel
def t103124 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t103124_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,10,3,8,0,2] [] [] t103124 = true := by
  decide +kernel
def t103123 : CertTree := (.conflictDup 2 4 4 6)
theorem t103123_ok : checkTreeNode 12 85 11 [1,4,10,6,9,7,0,3,8,0,2] [] [] t103123 = true := by
  decide +kernel
def t103122 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103122_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,3,8,0,2] [10] [] t103122 = true := by
  decide +kernel
def t103121 : CertTree := (.conflictDup 3 6 8 11)
theorem t103121_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,3,10,9,2] [] [] t103121 = true := by
  decide +kernel
def t103120 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t103120_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,3,0,9,2] [] [] t103120 = true := by
  decide +kernel
def t103119 : CertTree := (.conflictDup 0 3 4 6)
theorem t103119_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,3,0,9,2] [] [] t103119 = true := by
  decide +kernel
def t103118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103118_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,3,0,9,2] [10] [] t103118 = true := by
  decide +kernel
def t103117 : CertTree := (.conflictDup 7 9 9 11)
theorem t103117_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,3,9,10,2] [] [] t103117 = true := by
  decide +kernel
def t103116 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t103116_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,3,9,0,2] [] [] t103116 = true := by
  decide +kernel
def t103115 : CertTree := (.conflictDup 0 3 4 6)
theorem t103115_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,3,9,0,2] [] [] t103115 = true := by
  decide +kernel
def t103114 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103114_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,3,9,0,2] [10] [] t103114 = true := by
  decide +kernel
def t103113 : CertTree := (.branch false t142042 [(2,t142043),(5,t142044),(6,t142045)])
theorem t103113_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,0,3,9,8,2] [] [] t103113 = true := by
  dsimp only [t103113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142042_ok,t142043_ok,t142044_ok,t142045_ok]
  decide +kernel
def t103112 : CertTree := (.branch false t142038 [(2,t142039),(5,t142040),(8,t142041)])
theorem t103112_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,9,3,0,8,2] [] [] t103112 = true := by
  dsimp only [t103112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142038_ok,t142039_ok,t142040_ok,t142041_ok]
  decide +kernel
def t103111 : CertTree := (.branch false t142034 [(2,t142035),(6,t142036),(8,t142037)])
theorem t103111_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,3,0,8,2] [] [] t103111 = true := by
  dsimp only [t103111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142034_ok,t142035_ok,t142036_ok,t142037_ok]
  decide +kernel
def t103110 : CertTree := (.advance 7 9 t142033)
theorem t103110_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,3,8,10,2] [] [] t103110 = true := by
  dsimp only [t103110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142033_ok]
  decide +kernel
def t103109 : CertTree := (.conflictDup 3 5 6 8)
theorem t103109_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,10,3,8,0,2] [] [] t103109 = true := by
  decide +kernel
def t103108 : CertTree := (.conflictDup 2 4 4 6)
theorem t103108_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,0,3,8,0,2] [] [] t103108 = true := by
  decide +kernel
def t103107 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103107_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,3,8,0,2] [10] [] t103107 = true := by
  decide +kernel
def t103106 : CertTree := (.conflictDup 3 6 8 11)
theorem t103106_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,3,10,9,2] [] [] t103106 = true := by
  decide +kernel
def t103105 : CertTree := (.conflictDup 3 5 6 8)
theorem t103105_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,3,0,9,2] [] [] t103105 = true := by
  decide +kernel
def t103104 : CertTree := (.conflictDup 0 3 4 6)
theorem t103104_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,3,0,9,2] [] [] t103104 = true := by
  decide +kernel
def t103103 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103103_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,3,0,9,2] [10] [] t103103 = true := by
  decide +kernel
def t103102 : CertTree := (.conflictDup 7 9 9 11)
theorem t103102_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,3,9,10,2] [] [] t103102 = true := by
  decide +kernel
def t103101 : CertTree := (.conflictDup 3 5 6 8)
theorem t103101_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,3,9,0,2] [] [] t103101 = true := by
  decide +kernel
def t103100 : CertTree := (.conflictDup 0 3 4 6)
theorem t103100_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,3,9,0,2] [] [] t103100 = true := by
  decide +kernel
def t103099 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103099_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,3,9,0,2] [10] [] t103099 = true := by
  decide +kernel
def t65195 : CertTree := (.branch false t103144 [(2,t103145),(4,t103146),(5,t103147),(8,t103148)])
theorem t65195_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,8,3,0,7,2] [] [] t65195 = true := by
  dsimp only [t65195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103144_ok,t103145_ok,t103146_ok,t103147_ok,t103148_ok]
  decide +kernel
def t65194 : CertTree := (.branch false t103139 [(2,t103140),(4,t103141),(6,t103142),(8,t103143)])
theorem t65194_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,3,0,7,2] [] [] t65194 = true := by
  dsimp only [t65194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103139_ok,t103140_ok,t103141_ok,t103142_ok,t103143_ok]
  decide +kernel
def t65193 : CertTree := (.branch false t103134 [(2,t103135),(5,t103136),(6,t103137),(8,t103138)])
theorem t65193_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,3,0,7,2] [] [] t65193 = true := by
  dsimp only [t65193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103134_ok,t103135_ok,t103136_ok,t103137_ok,t103138_ok]
  decide +kernel
def t65192 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t65192_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,3,7,9,2] [] [] t65192 = true := by
  decide +kernel
def t65191 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65191_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,9,3,7,0,2] [] [] t65191 = true := by
  decide +kernel
def t65190 : CertTree := (.advance 7 9 t103133)
theorem t65190_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,0,3,7,0,2] [] [] t65190 = true := by
  dsimp only [t65190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103133_ok]
  decide +kernel
def t65189 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65189_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,0,3,7,0,2] [] [] t65189 = true := by
  decide +kernel
def t65188 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65188_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,3,7,0,2] [9] [] t65188 = true := by
  decide +kernel
def t65187 : CertTree := (.advance 7 9 t103132)
theorem t65187_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,3,7,9,2] [] [] t65187 = true := by
  dsimp only [t65187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103132_ok]
  decide +kernel
def t65186 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t65186_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,9,3,7,0,2] [] [] t65186 = true := by
  decide +kernel
def t65185 : CertTree := (.advance 7 9 t103131)
theorem t65185_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,0,3,7,0,2] [] [] t65185 = true := by
  dsimp only [t65185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103131_ok]
  decide +kernel
def t65184 : CertTree := (.conflictDup 0 3 3 5)
theorem t65184_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,0,3,7,0,2] [] [] t65184 = true := by
  decide +kernel
def t65183 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65183_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,3,7,0,2] [9] [] t65183 = true := by
  decide +kernel
def t65182 : CertTree := (.advance 6 8 t103130)
theorem t65182_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,3,0,9,2] [] [] t65182 = true := by
  dsimp only [t65182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103130_ok]
  decide +kernel
def t65181 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65181_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,3,9,0,2] [] [] t65181 = true := by
  decide +kernel
def t65180 : CertTree := (.conflictDup 3 5 5 7)
theorem t65180_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,7,3,0,0,2] [] [] t65180 = true := by
  decide +kernel
def t65179 : CertTree := (.conflictDup 2 4 5 7)
theorem t65179_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,7,3,0,0,2] [] [] t65179 = true := by
  decide +kernel
def t65178 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65178_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,3,0,0,2] [9] [] t65178 = true := by
  decide +kernel
def t65177 : CertTree := (.advance 9 11 t103129)
theorem t65177_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,3,9,8,2] [] [] t65177 = true := by
  dsimp only [t65177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103129_ok]
  decide +kernel
def t65176 : CertTree := (.advance 9 11 t103128)
theorem t65176_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,3,0,8,2] [] [] t65176 = true := by
  dsimp only [t65176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103128_ok]
  decide +kernel
def t65175 : CertTree := (.advance 9 11 t103127)
theorem t65175_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,3,0,8,2] [] [] t65175 = true := by
  dsimp only [t65175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103127_ok]
  decide +kernel
def t65174 : CertTree := (.advance 9 11 t103126)
theorem t65174_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,3,0,8,2] [] [] t65174 = true := by
  dsimp only [t65174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103126_ok]
  decide +kernel
def t65173 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65173_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,3,0,8,2] [9] [] t65173 = true := by
  decide +kernel
def t65172 : CertTree := (.conflictDup 7 9 9 11)
theorem t65172_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,3,8,9,2] [] [] t65172 = true := by
  decide +kernel
def t65171 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65171_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,3,8,0,2] [] [] t65171 = true := by
  decide +kernel
def t65170 : CertTree := (.branch false t103122 [(2,t103123),(6,t103124),(9,t103125)])
theorem t65170_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,3,8,0,2] [] [] t65170 = true := by
  dsimp only [t65170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103122_ok,t103123_ok,t103124_ok,t103125_ok]
  decide +kernel
def t65169 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65169_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,3,8,0,2] [] [] t65169 = true := by
  decide +kernel
def t65168 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65168_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,3,8,0,2] [9] [] t65168 = true := by
  decide +kernel
def t65167 : CertTree := (.conflictDup 6 8 9 11)
theorem t65167_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,3,0,9,2] [] [] t65167 = true := by
  decide +kernel
def t65166 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t65166_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,3,9,0,2] [] [] t65166 = true := by
  decide +kernel
def t65165 : CertTree := (.conflictDup 3 5 5 7)
theorem t65165_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,8,3,0,0,2] [] [] t65165 = true := by
  decide +kernel
def t65164 : CertTree := (.conflictDup 2 4 5 7)
theorem t65164_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,8,3,0,0,2] [] [] t65164 = true := by
  decide +kernel
def t65163 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65163_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,3,0,0,2] [9] [] t65163 = true := by
  decide +kernel
def t65162 : CertTree := (.branch false t103118 [(2,t103119),(6,t103120),(8,t103121)])
theorem t65162_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,3,0,9,2] [] [] t65162 = true := by
  dsimp only [t65162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103118_ok,t103119_ok,t103120_ok,t103121_ok]
  decide +kernel
def t65161 : CertTree := (.branch false t103114 [(2,t103115),(6,t103116),(9,t103117)])
theorem t65161_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,3,9,0,2] [] [] t65161 = true := by
  dsimp only [t65161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103114_ok,t103115_ok,t103116_ok,t103117_ok]
  decide +kernel
def t65160 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t65160_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,9,3,0,0,2] [] [] t65160 = true := by
  decide +kernel
def t65159 : CertTree := (.conflictDup 2 4 4 6)
theorem t65159_ok : checkTreeNode 12 85 10 [1,4,9,6,8,7,0,3,0,0,2] [] [] t65159 = true := by
  decide +kernel
def t65158 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65158_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,3,0,0,2] [9] [] t65158 = true := by
  decide +kernel
def t65157 : CertTree := (.advance 9 11 t103113)
theorem t65157_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,3,9,8,2] [] [] t65157 = true := by
  dsimp only [t65157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103113_ok]
  decide +kernel
def t65156 : CertTree := (.advance 9 11 t103112)
theorem t65156_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,3,0,8,2] [] [] t65156 = true := by
  dsimp only [t65156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103112_ok]
  decide +kernel
def t65155 : CertTree := (.advance 9 11 t103111)
theorem t65155_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,3,0,8,2] [] [] t65155 = true := by
  dsimp only [t65155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103111_ok]
  decide +kernel
def t65154 : CertTree := (.conflictDup 1 3 3 5)
theorem t65154_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,3,0,8,2] [] [] t65154 = true := by
  decide +kernel
def t65153 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t65153_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,3,0,8,2] [9] [] t65153 = true := by
  decide +kernel
def t65152 : CertTree := (.conflictDup 7 9 9 11)
theorem t65152_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,3,8,9,2] [] [] t65152 = true := by
  decide +kernel
def t65151 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t65151_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,3,8,0,2] [] [] t65151 = true := by
  decide +kernel
def t65150 : CertTree := (.branch false t103107 [(2,t103108),(6,t103109),(9,t103110)])
theorem t65150_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,3,8,0,2] [] [] t65150 = true := by
  dsimp only [t65150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103107_ok,t103108_ok,t103109_ok,t103110_ok]
  decide +kernel
def t65149 : CertTree := (.conflictDup 1 3 3 5)
theorem t65149_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,3,8,0,2] [] [] t65149 = true := by
  decide +kernel
def t65148 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t65148_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,3,8,0,2] [9] [] t65148 = true := by
  decide +kernel
def t65147 : CertTree := (.branch false t103103 [(2,t103104),(6,t103105),(8,t103106)])
theorem t65147_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,3,0,9,2] [] [] t65147 = true := by
  dsimp only [t65147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103103_ok,t103104_ok,t103105_ok,t103106_ok]
  decide +kernel
def t65146 : CertTree := (.branch false t103099 [(2,t103100),(6,t103101),(9,t103102)])
theorem t65146_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,3,9,0,2] [] [] t65146 = true := by
  dsimp only [t65146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103099_ok,t103100_ok,t103101_ok,t103102_ok]
  decide +kernel
def t65145 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t65145_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,9,3,0,0,2] [] [] t65145 = true := by
  decide +kernel
def t65144 : CertTree := (.conflictDup 2 4 4 6)
theorem t65144_ok : checkTreeNode 12 85 10 [1,4,9,6,7,8,0,3,0,0,2] [] [] t65144 = true := by
  decide +kernel
def t65143 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65143_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,3,0,0,2] [9] [] t65143 = true := by
  decide +kernel
def t34931 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t34931_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,3,8,7,2] [] [] t34931 = true := by
  decide +kernel
def t34930 : CertTree := (.advance 9 11 t65195)
theorem t34930_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,3,0,7,2] [] [] t34930 = true := by
  dsimp only [t34930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65195_ok]
  decide +kernel
def t34929 : CertTree := (.advance 9 11 t65194)
theorem t34929_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,3,0,7,2] [] [] t34929 = true := by
  dsimp only [t34929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65194_ok]
  decide +kernel
def t34928 : CertTree := (.advance 9 11 t65193)
theorem t34928_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,3,0,7,2] [] [] t34928 = true := by
  dsimp only [t34928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65193_ok]
  decide +kernel
def t34927 : CertTree := (.dual 2 [(1,p 0x132528226962948)] [])
theorem t34927_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,3,0,7,2] [] [] t34927 = true := by
  decide +kernel
def t34926 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t34926_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,3,0,7,2] [8] [] t34926 = true := by
  decide +kernel
def t34925 : CertTree := (.conflictDup 7 9 9 11)
theorem t34925_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,3,7,8,2] [] [] t34925 = true := by
  decide +kernel
def t34924 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34924_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,3,7,0,2] [] [] t34924 = true := by
  decide +kernel
def t34923 : CertTree := (.branch false t65188 [(2,t65189),(4,t65190),(6,t65191),(9,t65192)])
theorem t34923_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,3,7,0,2] [] [] t34923 = true := by
  dsimp only [t34923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65188_ok,t65189_ok,t65190_ok,t65191_ok,t65192_ok]
  decide +kernel
def t34922 : CertTree := (.branch false t65183 [(2,t65184),(5,t65185),(6,t65186),(9,t65187)])
theorem t34922_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,3,7,0,2] [] [] t34922 = true := by
  dsimp only [t34922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65183_ok,t65184_ok,t65185_ok,t65186_ok,t65187_ok]
  decide +kernel
def t34921 : CertTree := (.dual 9998 [(222,p 0x172d4916a4174d11ca40c51852882942),(111,p 0x5cb5245a904d13c72902946),(889,p 0x5cb5245a904d13c62902946),(111,p 0x5cb52452904cf3c62902946),(389,p 0x172d491e7962948),(111,p 0x294a1e318c),(223,p 0x318c)] [])
theorem t34921_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,3,7,0,2] [] [] t34921 = true := by
  decide +kernel
def t34920 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t34920_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,3,7,0,2] [8] [] t34920 = true := by
  decide +kernel
def t34919 : CertTree := (.conflictDup 6 8 9 11)
theorem t34919_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,3,0,8,2] [] [] t34919 = true := by
  decide +kernel
def t34918 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34918_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,3,8,0,2] [] [] t34918 = true := by
  decide +kernel
def t34917 : CertTree := (.branch false t65178 [(2,t65179),(4,t65180),(8,t65181),(9,t65182)])
theorem t34917_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,7,3,0,0,2] [] [] t34917 = true := by
  dsimp only [t34917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65178_ok,t65179_ok,t65180_ok,t65181_ok,t65182_ok]
  decide +kernel
def t34916 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34916_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,7,3,0,0,2] [] [] t34916 = true := by
  decide +kernel
def t34915 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t34915_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,7,3,0,0,2] [] [] t34915 = true := by
  decide +kernel
def t34914 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t34914_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,3,0,0,2] [8] [] t34914 = true := by
  decide +kernel
def t34913 : CertTree := (.branch false t65173 [(2,t65174),(4,t65175),(6,t65176),(8,t65177)])
theorem t34913_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,3,0,8,2] [] [] t34913 = true := by
  dsimp only [t34913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65173_ok,t65174_ok,t65175_ok,t65176_ok,t65177_ok]
  decide +kernel
def t34912 : CertTree := (.branch false t65168 [(2,t65169),(4,t65170),(6,t65171),(9,t65172)])
theorem t34912_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,3,8,0,2] [] [] t34912 = true := by
  dsimp only [t34912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65168_ok,t65169_ok,t65170_ok,t65171_ok,t65172_ok]
  decide +kernel
def t34911 : CertTree := (.branch false t65163 [(2,t65164),(4,t65165),(8,t65166),(9,t65167)])
theorem t34911_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,8,3,0,0,2] [] [] t34911 = true := by
  dsimp only [t34911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65163_ok,t65164_ok,t65165_ok,t65166_ok,t65167_ok]
  decide +kernel
def t34910 : CertTree := (.branch false t65158 [(2,t65159),(6,t65160),(8,t65161),(9,t65162)])
theorem t34910_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,0,3,0,0,2] [] [] t34910 = true := by
  dsimp only [t34910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65158_ok,t65159_ok,t65160_ok,t65161_ok,t65162_ok]
  decide +kernel
def t34909 : CertTree := (.dual 16 [(1,p 0x5d72d282241cc3462903146),(1,p 0x2eb92941120e61a3148),(1,p 0x2eb92941120e61a2948),(1,p 0x2e992941120e61a2948)] [])
theorem t34909_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,0,3,0,0,2] [] [] t34909 = true := by
  decide +kernel
def t34908 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t34908_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,3,0,0,2] [8] [] t34908 = true := by
  decide +kernel
def t34907 : CertTree := (.branch false t65153 [(2,t65154),(5,t65155),(6,t65156),(8,t65157)])
theorem t34907_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,3,0,8,2] [] [] t34907 = true := by
  dsimp only [t34907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65153_ok,t65154_ok,t65155_ok,t65156_ok,t65157_ok]
  decide +kernel
def t34906 : CertTree := (.branch false t65148 [(2,t65149),(5,t65150),(6,t65151),(9,t65152)])
theorem t34906_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,3,8,0,2] [] [] t34906 = true := by
  dsimp only [t34906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65148_ok,t65149_ok,t65150_ok,t65151_ok,t65152_ok]
  decide +kernel
def t34905 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34905_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,8,3,0,0,2] [] [] t34905 = true := by
  decide +kernel
def t34904 : CertTree := (.branch false t65143 [(2,t65144),(6,t65145),(8,t65146),(9,t65147)])
theorem t34904_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,0,3,0,0,2] [] [] t34904 = true := by
  dsimp only [t34904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65143_ok,t65144_ok,t65145_ok,t65146_ok,t65147_ok]
  decide +kernel
def t34903 : CertTree := (.conflictDup 0 3 3 5)
theorem t34903_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,0,3,0,0,2] [] [] t34903 = true := by
  decide +kernel
def t34902 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t34902_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,3,0,0,2] [8] [] t34902 = true := by
  decide +kernel
def t17669 : CertTree := (.branch false t34926 [(2,t34927),(4,t34928),(5,t34929),(6,t34930),(8,t34931)])
theorem t17669_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,3,0,7,2] [] [] t17669 = true := by
  dsimp only [t17669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34926_ok,t34927_ok,t34928_ok,t34929_ok,t34930_ok,t34931_ok]
  decide +kernel
def t17668 : CertTree := (.branch false t34920 [(2,t34921),(4,t34922),(5,t34923),(6,t34924),(9,t34925)])
theorem t17668_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,3,7,0,2] [] [] t17668 = true := by
  dsimp only [t17668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34920_ok,t34921_ok,t34922_ok,t34923_ok,t34924_ok,t34925_ok]
  decide +kernel
def t17667 : CertTree := (.branch false t34914 [(2,t34915),(4,t34916),(5,t34917),(8,t34918),(9,t34919)])
theorem t17667_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,7,3,0,0,2] [] [] t17667 = true := by
  dsimp only [t17667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34914_ok,t34915_ok,t34916_ok,t34917_ok,t34918_ok,t34919_ok]
  decide +kernel
def t17666 : CertTree := (.branch false t34908 [(2,t34909),(4,t34910),(6,t34911),(8,t34912),(9,t34913)])
theorem t17666_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,0,3,0,0,2] [] [] t17666 = true := by
  dsimp only [t17666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34908_ok,t34909_ok,t34910_ok,t34911_ok,t34912_ok,t34913_ok]
  decide +kernel
def t17665 : CertTree := (.branch false t34902 [(2,t34903),(5,t34904),(6,t34905),(8,t34906),(9,t34907)])
theorem t17665_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,0,3,0,0,2] [] [] t17665 = true := by
  dsimp only [t17665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34902_ok,t34903_ok,t34904_ok,t34905_ok,t34906_ok,t34907_ok]
  decide +kernel
def t17664 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t17664_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,0,3,0,0,2] [] [] t17664 = true := by
  decide +kernel
def t17663 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t17663_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,3,0,0,2] [7] [] t17663 = true := by
  decide +kernel
def t8239 : CertTree := (.branch false t17663 [(2,t17664),(4,t17665),(5,t17666),(6,t17667),(8,t17668),(9,t17669)])
theorem t8239_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,3,0,0,2] [] [] t8239 = true := by
  dsimp only [t8239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17663_ok,t17664_ok,t17665_ok,t17666_ok,t17667_ok,t17668_ok,t17669_ok]
  decide +kernel
end Pure12L85
