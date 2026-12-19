import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211220 : CertTree := (.conflictDup 0 4 8 11)
theorem t211220_ok : checkTreeNode 12 85 20 [1,6,11,9,13,2,10,4,19,5,3] [] [] t211220 = true := by
  decide +kernel
def t211219 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211219_ok : checkTreeNode 12 85 20 [1,6,11,9,13,2,10,4,0,5,3] [19] [] t211219 = true := by
  decide +kernel
def t211135 : CertTree := (.branch false t211219 [(8,t211220)])
theorem t211135_ok : checkTreeNode 12 85 19 [1,6,11,9,13,2,10,4,0,5,3] [] [] t211135 = true := by
  dsimp only [t211135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211219_ok,t211220_ok]
  decide +kernel
def t210944 : CertTree := (.advance 0 3 t211135)
theorem t210944_ok : checkTreeNode 12 85 18 [1,6,11,9,13,2,10,4,0,5,3] [] [] t210944 = true := by
  dsimp only [t210944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211135_ok]
  decide +kernel
def t210281 : CertTree := (.advance 1 3 t210944)
theorem t210281_ok : checkTreeNode 12 85 17 [1,6,11,9,13,2,10,4,0,5,3] [] [] t210281 = true := by
  dsimp only [t210281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210944_ok]
  decide +kernel
def t208515 : CertTree := (.conflictDup 4 7 8 11)
theorem t208515_ok : checkTreeNode 12 85 16 [1,6,0,9,11,2,10,4,15,5,3] [] [] t208515 = true := by
  decide +kernel
def t208514 : CertTree := (.conflictDup 0 3 3 6)
theorem t208514_ok : checkTreeNode 12 85 16 [1,6,15,9,11,2,10,4,0,5,3] [] [] t208514 = true := by
  decide +kernel
def t208513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208513_ok : checkTreeNode 12 85 16 [1,6,0,9,11,2,10,4,0,5,3] [15] [] t208513 = true := by
  decide +kernel
def t208512 : CertTree := (.advance 5 8 t210281)
theorem t208512_ok : checkTreeNode 12 85 16 [1,6,11,9,13,2,10,4,0,5,3] [] [] t208512 = true := by
  dsimp only [t208512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210281_ok]
  decide +kernel
def t202462 : CertTree := (.conflictDup 2 4 8 11)
theorem t202462_ok : checkTreeNode 12 85 15 [1,6,12,10,0,2,9,4,14,5,3] [] [] t202462 = true := by
  decide +kernel
def t202461 : CertTree := (.conflictDup 0 4 4 8)
theorem t202461_ok : checkTreeNode 12 85 15 [1,6,12,10,14,2,9,4,0,5,3] [] [] t202461 = true := by
  decide +kernel
def t202460 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202460_ok : checkTreeNode 12 85 15 [1,6,12,10,0,2,9,4,0,5,3] [14] [] t202460 = true := by
  decide +kernel
def t202459 : CertTree := (.branch false t208513 [(2,t208514),(8,t208515)])
theorem t202459_ok : checkTreeNode 12 85 15 [1,6,0,9,11,2,10,4,0,5,3] [] [] t202459 = true := by
  dsimp only [t202459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208513_ok,t208514_ok,t208515_ok]
  decide +kernel
def t202458 : CertTree := (.advance 4 6 t208512)
theorem t202458_ok : checkTreeNode 12 85 15 [1,6,11,9,13,2,10,4,0,5,3] [] [] t202458 = true := by
  dsimp only [t202458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208512_ok]
  decide +kernel
def t202457 : CertTree := (.conflictDup 3 5 8 10)
theorem t202457_ok : checkTreeNode 12 85 15 [1,6,0,9,10,2,11,4,14,5,3] [] [] t202457 = true := by
  decide +kernel
def t202456 : CertTree := (.conflictDup 2 4 4 7)
theorem t202456_ok : checkTreeNode 12 85 15 [1,6,14,9,10,2,11,4,0,5,3] [] [] t202456 = true := by
  decide +kernel
def t202455 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202455_ok : checkTreeNode 12 85 15 [1,6,0,9,10,2,11,4,0,5,3] [14] [] t202455 = true := by
  decide +kernel
def t188816 : CertTree := (.branch false t202460 [(4,t202461),(8,t202462)])
theorem t188816_ok : checkTreeNode 12 85 14 [1,6,12,10,0,2,9,4,0,5,3] [] [] t188816 = true := by
  dsimp only [t188816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202460_ok,t202461_ok,t202462_ok]
  decide +kernel
def t188815 : CertTree := (.conflictDup 3 6 8 11)
theorem t188815_ok : checkTreeNode 12 85 14 [1,6,0,10,9,2,12,4,13,5,3] [] [] t188815 = true := by
  decide +kernel
def t188814 : CertTree := (.conflictDup 2 4 4 7)
theorem t188814_ok : checkTreeNode 12 85 14 [1,6,13,10,9,2,12,4,0,5,3] [] [] t188814 = true := by
  decide +kernel
def t188813 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188813_ok : checkTreeNode 12 85 14 [1,6,0,10,9,2,12,4,0,5,3] [13] [] t188813 = true := by
  decide +kernel
def t188812 : CertTree := (.conflictDup 3 5 8 11)
theorem t188812_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,0,4,13,5,3] [] [] t188812 = true := by
  decide +kernel
def t188811 : CertTree := (.conflictDup 0 3 6 8)
theorem t188811_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,13,4,0,5,3] [] [] t188811 = true := by
  decide +kernel
def t188810 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188810_ok : checkTreeNode 12 85 14 [1,6,10,12,9,2,0,4,0,5,3] [13] [] t188810 = true := by
  decide +kernel
def t188809 : CertTree := (.advance 6 8 t202459)
theorem t188809_ok : checkTreeNode 12 85 14 [1,6,0,9,11,2,10,4,0,5,3] [] [] t188809 = true := by
  dsimp only [t188809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202459_ok]
  decide +kernel
def t188808 : CertTree := (.conflictDup 0 3 8 10)
theorem t188808_ok : checkTreeNode 12 85 14 [1,6,11,9,0,2,10,4,13,5,3] [] [] t188808 = true := by
  decide +kernel
def t188807 : CertTree := (.advance 6 8 t202458)
theorem t188807_ok : checkTreeNode 12 85 14 [1,6,11,9,13,2,10,4,0,5,3] [] [] t188807 = true := by
  dsimp only [t188807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202458_ok]
  decide +kernel
def t188806 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188806_ok : checkTreeNode 12 85 14 [1,6,11,9,0,2,10,4,0,5,3] [13] [] t188806 = true := by
  decide +kernel
def t188805 : CertTree := (.branch false t202455 [(2,t202456),(8,t202457)])
theorem t188805_ok : checkTreeNode 12 85 14 [1,6,0,9,10,2,11,4,0,5,3] [] [] t188805 = true := by
  dsimp only [t188805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202455_ok,t202456_ok,t202457_ok]
  decide +kernel
def t188804 : CertTree := (.conflictDup 3 6 8 11)
theorem t188804_ok : checkTreeNode 12 85 14 [1,6,11,9,10,2,0,4,13,5,3] [] [] t188804 = true := by
  decide +kernel
def t188803 : CertTree := (.conflictDup 1 3 6 8)
theorem t188803_ok : checkTreeNode 12 85 14 [1,6,11,9,10,2,13,4,0,5,3] [] [] t188803 = true := by
  decide +kernel
def t188802 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188802_ok : checkTreeNode 12 85 14 [1,6,11,9,10,2,0,4,0,5,3] [13] [] t188802 = true := by
  decide +kernel
def t188801 : CertTree := (.conflictDup 3 5 8 11)
theorem t188801_ok : checkTreeNode 12 85 14 [1,6,9,11,10,2,0,4,13,5,3] [] [] t188801 = true := by
  decide +kernel
def t188800 : CertTree := (.conflictDup 1 3 5 7)
theorem t188800_ok : checkTreeNode 12 85 14 [1,6,9,11,10,2,13,4,0,5,3] [] [] t188800 = true := by
  decide +kernel
def t188799 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188799_ok : checkTreeNode 12 85 14 [1,6,9,11,10,2,0,4,0,5,3] [13] [] t188799 = true := by
  decide +kernel
def t162081 : CertTree := (.conflictDup 0 3 8 10)
theorem t162081_ok : checkTreeNode 12 85 13 [1,10,6,0,7,2,0,4,12,5,3] [] [] t162081 = true := by
  decide +kernel
def t162080 : CertTree := (.conflictDup 1 3 6 8)
theorem t162080_ok : checkTreeNode 12 85 13 [1,10,6,0,7,2,12,4,0,5,3] [] [] t162080 = true := by
  decide +kernel
def t162079 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t162079_ok : checkTreeNode 12 85 13 [1,10,6,12,7,2,0,4,0,5,3] [] [] t162079 = true := by
  decide +kernel
def t162078 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162078_ok : checkTreeNode 12 85 13 [1,10,6,0,7,2,0,4,0,5,3] [12] [] t162078 = true := by
  decide +kernel
def t162077 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162077_ok : checkTreeNode 12 85 13 [1,6,0,10,0,2,9,4,12,5,3] [] [] t162077 = true := by
  decide +kernel
def t162076 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t162076_ok : checkTreeNode 12 85 13 [1,6,0,10,12,2,9,4,0,5,3] [] [] t162076 = true := by
  decide +kernel
def t162075 : CertTree := (.advance 6 8 t188816)
theorem t162075_ok : checkTreeNode 12 85 13 [1,6,12,10,0,2,9,4,0,5,3] [] [] t162075 = true := by
  dsimp only [t162075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188816_ok]
  decide +kernel
def t162074 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162074_ok : checkTreeNode 12 85 13 [1,6,0,10,0,2,9,4,0,5,3] [12] [] t162074 = true := by
  decide +kernel
def t162073 : CertTree := (.conflictDup 3 6 7 10)
theorem t162073_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,0,4,12,5,3] [] [] t162073 = true := by
  decide +kernel
def t162072 : CertTree := (.branch false t188813 [(2,t188814),(8,t188815)])
theorem t162072_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,12,4,0,5,3] [] [] t162072 = true := by
  dsimp only [t162072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188813_ok,t188814_ok,t188815_ok]
  decide +kernel
def t162071 : CertTree := (.conflictDup 0 3 3 5)
theorem t162071_ok : checkTreeNode 12 85 13 [1,6,12,10,9,2,0,4,0,5,3] [] [] t162071 = true := by
  decide +kernel
def t162070 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162070_ok : checkTreeNode 12 85 13 [1,6,0,10,9,2,0,4,0,5,3] [12] [] t162070 = true := by
  decide +kernel
def t162069 : CertTree := (.conflictDup 0 3 8 10)
theorem t162069_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,0,4,12,5,3] [] [] t162069 = true := by
  decide +kernel
def t162068 : CertTree := (.conflictDup 1 3 6 8)
theorem t162068_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,12,4,0,5,3] [] [] t162068 = true := by
  decide +kernel
def t162067 : CertTree := (.branch false t188810 [(6,t188811),(8,t188812)])
theorem t162067_ok : checkTreeNode 12 85 13 [1,6,10,12,9,2,0,4,0,5,3] [] [] t162067 = true := by
  dsimp only [t162067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188810_ok,t188811_ok,t188812_ok]
  decide +kernel
def t162066 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162066_ok : checkTreeNode 12 85 13 [1,6,10,0,9,2,0,4,0,5,3] [12] [] t162066 = true := by
  decide +kernel
def t162065 : CertTree := (.advance 4 6 t188809)
theorem t162065_ok : checkTreeNode 12 85 13 [1,6,0,9,11,2,10,4,0,5,3] [] [] t162065 = true := by
  dsimp only [t162065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188809_ok]
  decide +kernel
def t162064 : CertTree := (.branch false t188806 [(4,t188807),(8,t188808)])
theorem t162064_ok : checkTreeNode 12 85 13 [1,6,11,9,0,2,10,4,0,5,3] [] [] t162064 = true := by
  dsimp only [t162064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188806_ok,t188807_ok,t188808_ok]
  decide +kernel
def t162063 : CertTree := (.advance 5 7 t188805)
theorem t162063_ok : checkTreeNode 12 85 13 [1,6,0,9,10,2,11,4,0,5,3] [] [] t162063 = true := by
  dsimp only [t162063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188805_ok]
  decide +kernel
def t162062 : CertTree := (.branch false t188802 [(6,t188803),(8,t188804)])
theorem t162062_ok : checkTreeNode 12 85 13 [1,6,11,9,10,2,0,4,0,5,3] [] [] t162062 = true := by
  dsimp only [t162062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188802_ok,t188803_ok,t188804_ok]
  decide +kernel
def t162061 : CertTree := (.conflictDup 3 5 8 11)
theorem t162061_ok : checkTreeNode 12 85 13 [1,6,10,9,11,2,0,4,12,5,3] [] [] t162061 = true := by
  decide +kernel
def t162060 : CertTree := (.conflictDup 1 3 6 8)
theorem t162060_ok : checkTreeNode 12 85 13 [1,6,10,9,11,2,12,4,0,5,3] [] [] t162060 = true := by
  decide +kernel
def t162059 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162059_ok : checkTreeNode 12 85 13 [1,6,10,9,11,2,0,4,0,5,3] [12] [] t162059 = true := by
  decide +kernel
def t162058 : CertTree := (.branch false t188799 [(6,t188800),(8,t188801)])
theorem t162058_ok : checkTreeNode 12 85 13 [1,6,9,11,10,2,0,4,0,5,3] [] [] t162058 = true := by
  dsimp only [t162058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188799_ok,t188800_ok,t188801_ok]
  decide +kernel
def t162057 : CertTree := (.conflictDup 3 5 7 10)
theorem t162057_ok : checkTreeNode 12 85 13 [1,6,9,10,11,2,0,4,12,5,3] [] [] t162057 = true := by
  decide +kernel
def t162056 : CertTree := (.conflictDup 0 3 6 8)
theorem t162056_ok : checkTreeNode 12 85 13 [1,6,9,10,11,2,12,4,0,5,3] [] [] t162056 = true := by
  decide +kernel
def t162055 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162055_ok : checkTreeNode 12 85 13 [1,6,9,10,11,2,0,4,0,5,3] [12] [] t162055 = true := by
  decide +kernel
def t124063 : CertTree := (.conflictDup 1 3 8 10)
theorem t124063_ok : checkTreeNode 12 85 12 [1,9,7,6,0,2,0,4,11,5,3] [] [] t124063 = true := by
  decide +kernel
def t124062 : CertTree := (.conflictDup 0 3 5 8)
theorem t124062_ok : checkTreeNode 12 85 12 [1,9,7,6,0,2,11,4,0,5,3] [] [] t124062 = true := by
  decide +kernel
def t124061 : CertTree := (.conflictDup 2 4 4 6)
theorem t124061_ok : checkTreeNode 12 85 12 [1,9,7,6,11,2,0,4,0,5,3] [] [] t124061 = true := by
  decide +kernel
def t124060 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124060_ok : checkTreeNode 12 85 12 [1,9,7,6,0,2,0,4,0,5,3] [11] [] t124060 = true := by
  decide +kernel
def t124059 : CertTree := (.branch false t162078 [(3,t162079),(6,t162080),(8,t162081)])
theorem t124059_ok : checkTreeNode 12 85 12 [1,10,6,0,7,2,0,4,0,5,3] [] [] t124059 = true := by
  dsimp only [t124059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162078_ok,t162079_ok,t162080_ok,t162081_ok]
  decide +kernel
def t124058 : CertTree := (.conflictDup 0 3 8 10)
theorem t124058_ok : checkTreeNode 12 85 12 [1,9,6,7,0,2,0,4,11,5,3] [] [] t124058 = true := by
  decide +kernel
def t124057 : CertTree := (.conflictDup 1 3 6 8)
theorem t124057_ok : checkTreeNode 12 85 12 [1,9,6,7,0,2,11,4,0,5,3] [] [] t124057 = true := by
  decide +kernel
def t124056 : CertTree := (.conflictDup 2 4 4 6)
theorem t124056_ok : checkTreeNode 12 85 12 [1,9,6,7,11,2,0,4,0,5,3] [] [] t124056 = true := by
  decide +kernel
def t124055 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124055_ok : checkTreeNode 12 85 12 [1,9,6,7,0,2,0,4,0,5,3] [11] [] t124055 = true := by
  decide +kernel
def t124054 : CertTree := (.branch false t162074 [(2,t162075),(4,t162076),(8,t162077)])
theorem t124054_ok : checkTreeNode 12 85 12 [1,6,0,10,0,2,9,4,0,5,3] [] [] t124054 = true := by
  dsimp only [t124054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162074_ok,t162075_ok,t162076_ok,t162077_ok]
  decide +kernel
def t124053 : CertTree := (.branch false t162070 [(2,t162071),(6,t162072),(8,t162073)])
theorem t124053_ok : checkTreeNode 12 85 12 [1,6,0,10,9,2,0,4,0,5,3] [] [] t124053 = true := by
  dsimp only [t124053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162070_ok,t162071_ok,t162072_ok,t162073_ok]
  decide +kernel
def t124052 : CertTree := (.branch false t162066 [(3,t162067),(6,t162068),(8,t162069)])
theorem t124052_ok : checkTreeNode 12 85 12 [1,6,10,0,9,2,0,4,0,5,3] [] [] t124052 = true := by
  dsimp only [t124052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162066_ok,t162067_ok,t162068_ok,t162069_ok]
  decide +kernel
def t124051 : CertTree := (.conflictDup 5 8 8 10)
theorem t124051_ok : checkTreeNode 12 85 12 [1,6,0,9,0,2,10,4,11,5,3] [] [] t124051 = true := by
  decide +kernel
def t124050 : CertTree := (.advance 5 7 t162065)
theorem t124050_ok : checkTreeNode 12 85 12 [1,6,0,9,11,2,10,4,0,5,3] [] [] t124050 = true := by
  dsimp only [t124050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162065_ok]
  decide +kernel
def t124049 : CertTree := (.advance 5 7 t162064)
theorem t124049_ok : checkTreeNode 12 85 12 [1,6,11,9,0,2,10,4,0,5,3] [] [] t124049 = true := by
  dsimp only [t124049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162064_ok]
  decide +kernel
def t124048 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124048_ok : checkTreeNode 12 85 12 [1,6,0,9,0,2,10,4,0,5,3] [11] [] t124048 = true := by
  decide +kernel
def t124047 : CertTree := (.conflictDup 3 5 8 11)
theorem t124047_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,0,4,11,5,3] [] [] t124047 = true := by
  decide +kernel
def t124046 : CertTree := (.advance 4 6 t162063)
theorem t124046_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,11,4,0,5,3] [] [] t124046 = true := by
  dsimp only [t124046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162063_ok]
  decide +kernel
def t124045 : CertTree := (.advance 4 6 t162062)
theorem t124045_ok : checkTreeNode 12 85 12 [1,6,11,9,10,2,0,4,0,5,3] [] [] t124045 = true := by
  dsimp only [t124045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162062_ok]
  decide +kernel
def t124044 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124044_ok : checkTreeNode 12 85 12 [1,6,0,9,10,2,0,4,0,5,3] [11] [] t124044 = true := by
  decide +kernel
def t124043 : CertTree := (.conflictDup 2 4 8 11)
theorem t124043_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,0,4,11,5,3] [] [] t124043 = true := by
  decide +kernel
def t124042 : CertTree := (.conflictDup 0 3 5 8)
theorem t124042_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,11,4,0,5,3] [] [] t124042 = true := by
  decide +kernel
def t124041 : CertTree := (.branch false t162059 [(6,t162060),(8,t162061)])
theorem t124041_ok : checkTreeNode 12 85 12 [1,6,10,9,11,2,0,4,0,5,3] [] [] t124041 = true := by
  dsimp only [t124041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162059_ok,t162060_ok,t162061_ok]
  decide +kernel
def t124040 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124040_ok : checkTreeNode 12 85 12 [1,6,10,9,0,2,0,4,0,5,3] [11] [] t124040 = true := by
  decide +kernel
def t124039 : CertTree := (.conflictDup 0 3 8 10)
theorem t124039_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,0,4,11,5,3] [] [] t124039 = true := by
  decide +kernel
def t124038 : CertTree := (.conflictDup 1 3 6 8)
theorem t124038_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,11,4,0,5,3] [] [] t124038 = true := by
  decide +kernel
def t124037 : CertTree := (.advance 4 6 t162058)
theorem t124037_ok : checkTreeNode 12 85 12 [1,6,9,11,10,2,0,4,0,5,3] [] [] t124037 = true := by
  dsimp only [t124037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162058_ok]
  decide +kernel
def t124036 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t124036_ok : checkTreeNode 12 85 12 [1,6,9,0,10,2,0,4,0,5,3] [11] [] t124036 = true := by
  decide +kernel
def t124035 : CertTree := (.conflictDup 2 4 8 11)
theorem t124035_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,0,4,11,5,3] [] [] t124035 = true := by
  decide +kernel
def t124034 : CertTree := (.conflictDup 1 3 6 8)
theorem t124034_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,11,4,0,5,3] [] [] t124034 = true := by
  decide +kernel
def t124033 : CertTree := (.branch false t162055 [(6,t162056),(8,t162057)])
theorem t124033_ok : checkTreeNode 12 85 12 [1,6,9,10,11,2,0,4,0,5,3] [] [] t124033 = true := by
  dsimp only [t124033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162055_ok,t162056_ok,t162057_ok]
  decide +kernel
def t124032 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124032_ok : checkTreeNode 12 85 12 [1,6,9,10,0,2,0,4,0,5,3] [11] [] t124032 = true := by
  decide +kernel
def t124031 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124031_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,10,4,11,6,3] [] [] t124031 = true := by
  decide +kernel
def t124030 : CertTree := (.conflictDup 3 5 5 8)
theorem t124030_ok : checkTreeNode 12 85 12 [1,7,0,5,11,2,10,4,0,6,3] [] [] t124030 = true := by
  decide +kernel
def t124029 : CertTree := (.conflictDup 2 4 5 8)
theorem t124029_ok : checkTreeNode 12 85 12 [1,7,11,5,0,2,10,4,0,6,3] [] [] t124029 = true := by
  decide +kernel
def t124028 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124028_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,10,4,0,6,3] [11] [] t124028 = true := by
  decide +kernel
def t124027 : CertTree := (.conflictDup 3 6 8 10)
theorem t124027_ok : checkTreeNode 12 85 12 [1,7,0,5,10,2,0,4,11,6,3] [] [] t124027 = true := by
  decide +kernel
def t124026 : CertTree := (.conflictDup 3 5 6 8)
theorem t124026_ok : checkTreeNode 12 85 12 [1,7,0,5,10,2,11,4,0,6,3] [] [] t124026 = true := by
  decide +kernel
def t124025 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t124025_ok : checkTreeNode 12 85 12 [1,7,11,5,10,2,0,4,0,6,3] [] [] t124025 = true := by
  decide +kernel
def t124024 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124024_ok : checkTreeNode 12 85 12 [1,7,0,5,10,2,0,4,0,6,3] [11] [] t124024 = true := by
  decide +kernel
def t124023 : CertTree := (.conflictDup 1 3 8 10)
theorem t124023_ok : checkTreeNode 12 85 12 [1,7,10,5,0,2,0,4,11,6,3] [] [] t124023 = true := by
  decide +kernel
def t124022 : CertTree := (.conflictDup 2 4 6 8)
theorem t124022_ok : checkTreeNode 12 85 12 [1,7,10,5,0,2,11,4,0,6,3] [] [] t124022 = true := by
  decide +kernel
def t124021 : CertTree := (.conflictDup 0 3 3 6)
theorem t124021_ok : checkTreeNode 12 85 12 [1,7,10,5,11,2,0,4,0,6,3] [] [] t124021 = true := by
  decide +kernel
def t124020 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124020_ok : checkTreeNode 12 85 12 [1,7,10,5,0,2,0,4,0,6,3] [11] [] t124020 = true := by
  decide +kernel
def t87032 : CertTree := (.branch false t124060 [(4,t124061),(6,t124062),(8,t124063)])
theorem t87032_ok : checkTreeNode 12 85 11 [1,9,7,6,0,2,0,4,0,5,3] [] [] t87032 = true := by
  dsimp only [t87032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124060_ok,t124061_ok,t124062_ok,t124063_ok]
  decide +kernel
def t87031 : CertTree := (.dual 20 [(1,p 0x1120e60e728d1883122082),(3,p 0x1120e60e728d10830e1882)] [])
theorem t87031_ok : checkTreeNode 12 85 11 [1,0,6,0,7,2,0,4,10,5,3] [] [] t87031 = true := by
  decide +kernel
def t87030 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t87030_ok : checkTreeNode 12 85 11 [1,0,6,0,7,2,10,4,0,5,3] [] [] t87030 = true := by
  decide +kernel
def t87029 : CertTree := (.dual 9999 [(306,p 0x5cb4a0b96730839441c81ce31a3082),(102,p 0x2e5a504c839839ca1ce4162082),(816,p 0x172d282241cc1ce5122082),(103,p 0x16948f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t87029_ok : checkTreeNode 12 85 11 [1,0,6,10,7,2,0,4,0,5,3] [] [] t87029 = true := by
  decide +kernel
def t87028 : CertTree := (.advance 0 2 t124059)
theorem t87028_ok : checkTreeNode 12 85 11 [1,10,6,0,7,2,0,4,0,5,3] [] [] t87028 = true := by
  dsimp only [t87028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124059_ok]
  decide +kernel
def t87027 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t87027_ok : checkTreeNode 12 85 11 [1,0,6,0,7,2,0,4,0,5,3] [10] [] t87027 = true := by
  decide +kernel
def t87026 : CertTree := (.branch false t124055 [(4,t124056),(6,t124057),(8,t124058)])
theorem t87026_ok : checkTreeNode 12 85 11 [1,9,6,7,0,2,0,4,0,5,3] [] [] t87026 = true := by
  dsimp only [t87026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124055_ok,t124056_ok,t124057_ok,t124058_ok]
  decide +kernel
def t87025 : CertTree := (.conflictDup 5 8 8 10)
theorem t87025_ok : checkTreeNode 12 85 11 [1,6,0,0,0,2,9,4,10,5,3] [] [] t87025 = true := by
  decide +kernel
def t87024 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t87024_ok : checkTreeNode 12 85 11 [1,6,0,0,10,2,9,4,0,5,3] [] [] t87024 = true := by
  decide +kernel
def t87023 : CertTree := (.advance 5 7 t124054)
theorem t87023_ok : checkTreeNode 12 85 11 [1,6,0,10,0,2,9,4,0,5,3] [] [] t87023 = true := by
  dsimp only [t87023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124054_ok]
  decide +kernel
def t87022 : CertTree := (.dual 4 [(1,p 0x1525281a2108),(1,p 0x25291a2108),(2,p 0x2108)] [])
theorem t87022_ok : checkTreeNode 12 85 11 [1,6,10,0,0,2,9,4,0,5,3] [] [] t87022 = true := by
  decide +kernel
def t87021 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t87021_ok : checkTreeNode 12 85 11 [1,6,0,0,0,2,9,4,0,5,3] [10] [] t87021 = true := by
  decide +kernel
def t87020 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t87020_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,0,4,10,5,3] [] [] t87020 = true := by
  decide +kernel
def t87019 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t87019_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,10,4,0,5,3] [] [] t87019 = true := by
  decide +kernel
def t87018 : CertTree := (.advance 4 6 t124053)
theorem t87018_ok : checkTreeNode 12 85 11 [1,6,0,10,9,2,0,4,0,5,3] [] [] t87018 = true := by
  dsimp only [t87018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124053_ok]
  decide +kernel
def t87017 : CertTree := (.advance 4 6 t124052)
theorem t87017_ok : checkTreeNode 12 85 11 [1,6,10,0,9,2,0,4,0,5,3] [] [] t87017 = true := by
  dsimp only [t87017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124052_ok]
  decide +kernel
def t87016 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t87016_ok : checkTreeNode 12 85 11 [1,6,0,0,9,2,0,4,0,5,3] [10] [] t87016 = true := by
  decide +kernel
def t87015 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t87015_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,0,4,10,5,3] [] [] t87015 = true := by
  decide +kernel
def t87014 : CertTree := (.branch false t124048 [(2,t124049),(4,t124050),(8,t124051)])
theorem t87014_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,10,4,0,5,3] [] [] t87014 = true := by
  dsimp only [t87014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124048_ok,t124049_ok,t124050_ok,t124051_ok]
  decide +kernel
def t87013 : CertTree := (.branch false t124044 [(2,t124045),(6,t124046),(8,t124047)])
theorem t87013_ok : checkTreeNode 12 85 11 [1,6,0,9,10,2,0,4,0,5,3] [] [] t87013 = true := by
  dsimp only [t87013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124044_ok,t124045_ok,t124046_ok,t124047_ok]
  decide +kernel
def t87012 : CertTree := (.branch false t124040 [(4,t124041),(6,t124042),(8,t124043)])
theorem t87012_ok : checkTreeNode 12 85 11 [1,6,10,9,0,2,0,4,0,5,3] [] [] t87012 = true := by
  dsimp only [t87012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124040_ok,t124041_ok,t124042_ok,t124043_ok]
  decide +kernel
def t87011 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87011_ok : checkTreeNode 12 85 11 [1,6,0,9,0,2,0,4,0,5,3] [10] [] t87011 = true := by
  decide +kernel
def t87010 : CertTree := (.conflictDup 1 3 8 10)
theorem t87010_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,0,4,10,5,3] [] [] t87010 = true := by
  decide +kernel
def t87009 : CertTree := (.conflictDup 0 3 5 8)
theorem t87009_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,10,4,0,5,3] [] [] t87009 = true := by
  decide +kernel
def t87008 : CertTree := (.branch false t124036 [(3,t124037),(6,t124038),(8,t124039)])
theorem t87008_ok : checkTreeNode 12 85 11 [1,6,9,0,10,2,0,4,0,5,3] [] [] t87008 = true := by
  dsimp only [t87008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124036_ok,t124037_ok,t124038_ok,t124039_ok]
  decide +kernel
def t87007 : CertTree := (.branch false t124032 [(4,t124033),(6,t124034),(8,t124035)])
theorem t87007_ok : checkTreeNode 12 85 11 [1,6,9,10,0,2,0,4,0,5,3] [] [] t87007 = true := by
  dsimp only [t87007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124032_ok,t124033_ok,t124034_ok,t124035_ok]
  decide +kernel
def t87006 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t87006_ok : checkTreeNode 12 85 11 [1,6,9,0,0,2,0,4,0,5,3] [10] [] t87006 = true := by
  decide +kernel
def t87005 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t87005_ok : checkTreeNode 12 85 11 [1,7,0,5,0,2,0,4,10,6,3] [] [] t87005 = true := by
  decide +kernel
def t87004 : CertTree := (.branch false t124028 [(2,t124029),(4,t124030),(8,t124031)])
theorem t87004_ok : checkTreeNode 12 85 11 [1,7,0,5,0,2,10,4,0,6,3] [] [] t87004 = true := by
  dsimp only [t87004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124028_ok,t124029_ok,t124030_ok,t124031_ok]
  decide +kernel
def t87003 : CertTree := (.branch false t124024 [(2,t124025),(6,t124026),(8,t124027)])
theorem t87003_ok : checkTreeNode 12 85 11 [1,7,0,5,10,2,0,4,0,6,3] [] [] t87003 = true := by
  dsimp only [t87003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124024_ok,t124025_ok,t124026_ok,t124027_ok]
  decide +kernel
def t87002 : CertTree := (.branch false t124020 [(4,t124021),(6,t124022),(8,t124023)])
theorem t87002_ok : checkTreeNode 12 85 11 [1,7,10,5,0,2,0,4,0,6,3] [] [] t87002 = true := by
  dsimp only [t87002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124020_ok,t124021_ok,t124022_ok,t124023_ok]
  decide +kernel
def t87001 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87001_ok : checkTreeNode 12 85 11 [1,7,0,5,0,2,0,4,0,6,3] [10] [] t87001 = true := by
  decide +kernel
def t87000 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t87000_ok : checkTreeNode 12 85 11 [1,6,0,5,0,2,10,4,9,8,3] [] [] t87000 = true := by
  decide +kernel
def t86999 : CertTree := (.conflictDup 3 6 8 10)
theorem t86999_ok : checkTreeNode 12 85 11 [1,6,0,5,10,2,0,4,9,8,3] [] [] t86999 = true := by
  decide +kernel
def t86998 : CertTree := (.conflictDup 0 3 8 10)
theorem t86998_ok : checkTreeNode 12 85 11 [1,6,10,5,0,2,0,4,9,8,3] [] [] t86998 = true := by
  decide +kernel
def t86997 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86997_ok : checkTreeNode 12 85 11 [1,6,0,5,0,2,0,4,9,8,3] [10] [] t86997 = true := by
  decide +kernel
def t51100 : CertTree := (.conflictDup 2 4 7 9)
theorem t51100_ok : checkTreeNode 12 85 10 [1,0,7,6,0,2,0,4,9,5,3] [] [] t51100 = true := by
  decide +kernel
def t51099 : CertTree := (.conflictDup 2 4 6 8)
theorem t51099_ok : checkTreeNode 12 85 10 [1,0,7,6,0,2,9,4,0,5,3] [] [] t51099 = true := by
  decide +kernel
def t51098 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51098_ok : checkTreeNode 12 85 10 [1,0,7,6,9,2,0,4,0,5,3] [] [] t51098 = true := by
  decide +kernel
def t51097 : CertTree := (.advance 0 2 t87032)
theorem t51097_ok : checkTreeNode 12 85 10 [1,9,7,6,0,2,0,4,0,5,3] [] [] t51097 = true := by
  dsimp only [t51097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87032_ok]
  decide +kernel
def t51096 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51096_ok : checkTreeNode 12 85 10 [1,0,7,6,0,2,0,4,0,5,3] [9] [] t51096 = true := by
  decide +kernel
def t51095 : CertTree := (.branch false t87027 [(1,t87028),(3,t87029),(6,t87030),(8,t87031)])
theorem t51095_ok : checkTreeNode 12 85 10 [1,0,6,0,7,2,0,4,0,5,3] [] [] t51095 = true := by
  dsimp only [t51095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87027_ok,t87028_ok,t87029_ok,t87030_ok,t87031_ok]
  decide +kernel
def t51094 : CertTree := (.conflictDup 2 4 7 9)
theorem t51094_ok : checkTreeNode 12 85 10 [1,0,6,7,0,2,0,4,9,5,3] [] [] t51094 = true := by
  decide +kernel
def t51093 : CertTree := (.conflictDup 2 4 6 8)
theorem t51093_ok : checkTreeNode 12 85 10 [1,0,6,7,0,2,9,4,0,5,3] [] [] t51093 = true := by
  decide +kernel
def t51092 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t51092_ok : checkTreeNode 12 85 10 [1,0,6,7,9,2,0,4,0,5,3] [] [] t51092 = true := by
  decide +kernel
def t51091 : CertTree := (.advance 0 2 t87026)
theorem t51091_ok : checkTreeNode 12 85 10 [1,9,6,7,0,2,0,4,0,5,3] [] [] t51091 = true := by
  dsimp only [t51091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87026_ok]
  decide +kernel
def t51090 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51090_ok : checkTreeNode 12 85 10 [1,0,6,7,0,2,0,4,0,5,3] [9] [] t51090 = true := by
  decide +kernel
def t51089 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t51089_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,0,4,9,5,3] [] [] t51089 = true := by
  decide +kernel
def t51088 : CertTree := (.branch false t87021 [(2,t87022),(3,t87023),(4,t87024),(8,t87025)])
theorem t51088_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,9,4,0,5,3] [] [] t51088 = true := by
  dsimp only [t51088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87021_ok,t87022_ok,t87023_ok,t87024_ok,t87025_ok]
  decide +kernel
def t51087 : CertTree := (.branch false t87016 [(2,t87017),(3,t87018),(6,t87019),(8,t87020)])
theorem t51087_ok : checkTreeNode 12 85 10 [1,6,0,0,9,2,0,4,0,5,3] [] [] t51087 = true := by
  dsimp only [t51087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87016_ok,t87017_ok,t87018_ok,t87019_ok,t87020_ok]
  decide +kernel
def t51086 : CertTree := (.branch false t87011 [(2,t87012),(4,t87013),(6,t87014),(8,t87015)])
theorem t51086_ok : checkTreeNode 12 85 10 [1,6,0,9,0,2,0,4,0,5,3] [] [] t51086 = true := by
  dsimp only [t51086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87011_ok,t87012_ok,t87013_ok,t87014_ok,t87015_ok]
  decide +kernel
def t51085 : CertTree := (.branch false t87006 [(3,t87007),(4,t87008),(6,t87009),(8,t87010)])
theorem t51085_ok : checkTreeNode 12 85 10 [1,6,9,0,0,2,0,4,0,5,3] [] [] t51085 = true := by
  dsimp only [t51085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87006_ok,t87007_ok,t87008_ok,t87009_ok,t87010_ok]
  decide +kernel
def t51084 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t51084_ok : checkTreeNode 12 85 10 [1,6,0,0,0,2,0,4,0,5,3] [9] [] t51084 = true := by
  decide +kernel
def t51083 : CertTree := (.branch false t87001 [(2,t87002),(4,t87003),(6,t87004),(8,t87005)])
theorem t51083_ok : checkTreeNode 12 85 10 [1,7,0,5,0,2,0,4,0,6,3] [] [] t51083 = true := by
  dsimp only [t51083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87001_ok,t87002_ok,t87003_ok,t87004_ok,t87005_ok]
  decide +kernel
def t51082 : CertTree := (.branch false t86997 [(2,t86998),(4,t86999),(6,t87000)])
theorem t51082_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,4,9,8,3] [] [] t51082 = true := by
  dsimp only [t51082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86997_ok,t86998_ok,t86999_ok,t87000_ok]
  decide +kernel
def t51081 : CertTree := (.conflictDup 5 7 9 11)
theorem t51081_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,9,4,0,8,3] [] [] t51081 = true := by
  decide +kernel
def t51080 : CertTree := (.conflictDup 4 6 9 11)
theorem t51080_ok : checkTreeNode 12 85 10 [1,6,0,5,9,2,0,4,0,8,3] [] [] t51080 = true := by
  decide +kernel
def t51079 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t51079_ok : checkTreeNode 12 85 10 [1,6,9,5,0,2,0,4,0,8,3] [] [] t51079 = true := by
  decide +kernel
def t51078 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t51078_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,4,0,8,3] [9] [] t51078 = true := by
  decide +kernel
def t26737 : CertTree := (.branch false t51096 [(1,t51097),(4,t51098),(6,t51099),(8,t51100)])
theorem t26737_ok : checkTreeNode 12 85 9 [1,0,7,6,0,2,0,4,0,5,3] [] [] t26737 = true := by
  dsimp only [t26737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51096_ok,t51097_ok,t51098_ok,t51099_ok,t51100_ok]
  decide +kernel
def t26736 : CertTree := (.advance 4 6 t51095)
theorem t26736_ok : checkTreeNode 12 85 9 [1,0,6,0,7,2,0,4,0,5,3] [] [] t26736 = true := by
  dsimp only [t26736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51095_ok]
  decide +kernel
def t26735 : CertTree := (.branch false t51090 [(1,t51091),(4,t51092),(6,t51093),(8,t51094)])
theorem t26735_ok : checkTreeNode 12 85 9 [1,0,6,7,0,2,0,4,0,5,3] [] [] t26735 = true := by
  dsimp only [t26735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51090_ok,t51091_ok,t51092_ok,t51093_ok,t51094_ok]
  decide +kernel
def t26734 : CertTree := (.branch false t51084 [(2,t51085),(3,t51086),(4,t51087),(6,t51088),(8,t51089)])
theorem t26734_ok : checkTreeNode 12 85 9 [1,6,0,0,0,2,0,4,0,5,3] [] [] t26734 = true := by
  dsimp only [t26734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51084_ok,t51085_ok,t51086_ok,t51087_ok,t51088_ok,t51089_ok]
  decide +kernel
def t26733 : CertTree := (.dual 9999 [(263,p 0x2e59cc28e52269a3082),(1053,p 0x2239cc1ce51a58e1882),(526,p 0x111ce61638e1882)] [])
theorem t26733_ok : checkTreeNode 12 85 9 [1,0,0,0,5,2,0,4,8,6,3] [] [] t26733 = true := by
  decide +kernel
def t26732 : CertTree := (.dual 9998 [(588,p 0xb96940b49c5a4c2d25227962882),(1177,p 0x25291638a1082),(1470,p 0xa1082)] [])
theorem t26732_ok : checkTreeNode 12 85 9 [1,0,0,0,5,2,8,4,0,6,3] [] [] t26732 = true := by
  decide +kernel
def t26731 : CertTree := (.dual 100 [(4,p 0xb9694172ce612728839069a3082),(5,p 0x5cb4a089073073946922082),(3,p 0x5cb4a0890730739448e1882),(9,p 0xa1082)] [])
theorem t26731_ok : checkTreeNode 12 85 9 [1,0,0,8,5,2,0,4,0,6,3] [] [] t26731 = true := by
  decide +kernel
def t26730 : CertTree := (.dual 10002 [(1667,p 0xb96941120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t26730_ok : checkTreeNode 12 85 9 [1,0,8,0,5,2,0,4,0,6,3] [] [] t26730 = true := by
  decide +kernel
def t26729 : CertTree := (.conflictDup 0 2 9 11)
theorem t26729_ok : checkTreeNode 12 85 9 [1,8,0,0,5,2,0,4,0,6,3] [] [] t26729 = true := by
  decide +kernel
def t26728 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t26728_ok : checkTreeNode 12 85 9 [1,0,0,0,5,2,0,4,0,6,3] [8] [] t26728 = true := by
  decide +kernel
def t26727 : CertTree := (.advance 9 11 t51083)
theorem t26727_ok : checkTreeNode 12 85 9 [1,7,0,5,0,2,0,4,0,6,3] [] [] t26727 = true := by
  dsimp only [t26727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51083_ok]
  decide +kernel
def t26726 : CertTree := (.branch false t51078 [(2,t51079),(4,t51080),(6,t51081),(8,t51082)])
theorem t26726_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,4,0,8,3] [] [] t26726 = true := by
  dsimp only [t26726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51078_ok,t51079_ok,t51080_ok,t51081_ok,t51082_ok]
  decide +kernel
def t26725 : CertTree := (.dual 42 [(2,p 0x172d4916a4172ce626414834618830c2),(3,p 0x172d4916a41120e61a314824418820c2)] [])
theorem t26725_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,4,8,0,3] [] [] t26725 = true := by
  decide +kernel
def t26724 : CertTree := (.dual 20 [(1,p 0x175cb4a05a4e2d262241483c618830c2),(1,p 0x175cb4a04a4e25261e314824418820c2),(1,p 0xa52818c6)] [])
theorem t26724_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,8,4,0,0,3] [] [] t26724 = true := by
  decide +kernel
def t26723 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26723_ok : checkTreeNode 12 85 9 [1,6,0,5,8,2,0,4,0,0,3] [] [] t26723 = true := by
  decide +kernel
def t26722 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26722_ok : checkTreeNode 12 85 9 [1,6,8,5,0,2,0,4,0,0,3] [] [] t26722 = true := by
  decide +kernel
def t26721 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26721_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,4,0,0,3] [8] [] t26721 = true := by
  decide +kernel
def t13301 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13301_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,4,7,5,3] [] [] t13301 = true := by
  decide +kernel
def t13300 : CertTree := (.dual 80 [(4,p 0xb96940b49c5a4c44829079a3082),(2,p 0xb96940b49c524c4472907922082),(5,p 0xa4a438a1082),(5,p 0x38a1082),(4,p 0xa1082)] [])
theorem t13300_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,7,4,0,5,3] [] [] t13300 = true := by
  decide +kernel
def t13299 : CertTree := (.dual 10005 [(417,p 0xb9694172ce612728839069a3082),(625,p 0x5cb4a089073083946922082),(833,p 0x25290a1082),(208,p 0xa1082)] [])
theorem t13299_ok : checkTreeNode 12 85 8 [1,0,0,6,7,2,0,4,0,5,3] [] [] t13299 = true := by
  decide +kernel
def t13298 : CertTree := (.advance 9 11 t26737)
theorem t13298_ok : checkTreeNode 12 85 8 [1,0,7,6,0,2,0,4,0,5,3] [] [] t13298 = true := by
  dsimp only [t13298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26737_ok]
  decide +kernel
def t13297 : CertTree := (.conflictDup 0 2 9 11)
theorem t13297_ok : checkTreeNode 12 85 8 [1,7,0,6,0,2,0,4,0,5,3] [] [] t13297 = true := by
  decide +kernel
def t13296 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t13296_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,4,0,5,3] [7] [] t13296 = true := by
  decide +kernel
def t13295 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13295_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,4,7,5,3] [] [] t13295 = true := by
  decide +kernel
def t13294 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t13294_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,7,4,0,5,3] [] [] t13294 = true := by
  decide +kernel
def t13293 : CertTree := (.advance 9 11 t26736)
theorem t13293_ok : checkTreeNode 12 85 8 [1,0,6,0,7,2,0,4,0,5,3] [] [] t13293 = true := by
  dsimp only [t13293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26736_ok]
  decide +kernel
def t13292 : CertTree := (.advance 9 11 t26735)
theorem t13292_ok : checkTreeNode 12 85 8 [1,0,6,7,0,2,0,4,0,5,3] [] [] t13292 = true := by
  dsimp only [t13292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26735_ok]
  decide +kernel
def t13291 : CertTree := (.conflictDup 0 2 9 11)
theorem t13291_ok : checkTreeNode 12 85 8 [1,7,6,0,0,2,0,4,0,5,3] [] [] t13291 = true := by
  decide +kernel
def t13290 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13290_ok : checkTreeNode 12 85 8 [1,0,6,0,0,2,0,4,0,5,3] [7] [] t13290 = true := by
  decide +kernel
def t13289 : CertTree := (.advance 9 11 t26734)
theorem t13289_ok : checkTreeNode 12 85 8 [1,6,0,0,0,2,0,4,0,5,3] [] [] t13289 = true := by
  dsimp only [t13289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26734_ok]
  decide +kernel
def t13288 : CertTree := (.branch false t26728 [(1,t26729),(2,t26730),(3,t26731),(6,t26732),(8,t26733)])
theorem t13288_ok : checkTreeNode 12 85 8 [1,0,0,0,5,2,0,4,0,6,3] [] [] t13288 = true := by
  dsimp only [t13288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26728_ok,t26729_ok,t26730_ok,t26731_ok,t26732_ok,t26733_ok]
  decide +kernel
def t13287 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13287_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,4,7,6,3] [] [] t13287 = true := by
  decide +kernel
def t13286 : CertTree := (.conflictDup 5 7 9 11)
theorem t13286_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,7,4,0,6,3] [] [] t13286 = true := by
  decide +kernel
def t13285 : CertTree := (.conflictDup 4 6 9 11)
theorem t13285_ok : checkTreeNode 12 85 8 [1,0,0,5,7,2,0,4,0,6,3] [] [] t13285 = true := by
  decide +kernel
def t13284 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13284_ok : checkTreeNode 12 85 8 [1,0,7,5,0,2,0,4,0,6,3] [] [] t13284 = true := by
  decide +kernel
def t13283 : CertTree := (.advance 0 2 t26727)
theorem t13283_ok : checkTreeNode 12 85 8 [1,7,0,5,0,2,0,4,0,6,3] [] [] t13283 = true := by
  dsimp only [t13283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26727_ok]
  decide +kernel
def t13282 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t13282_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,4,0,6,3] [7] [] t13282 = true := by
  decide +kernel
def t13281 : CertTree := (.branch false t26721 [(2,t26722),(4,t26723),(6,t26724),(8,t26725),(9,t26726)])
theorem t13281_ok : checkTreeNode 12 85 8 [1,6,0,5,0,2,0,4,0,0,3] [] [] t13281 = true := by
  dsimp only [t13281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26721_ok,t26722_ok,t26723_ok,t26724_ok,t26725_ok,t26726_ok]
  decide +kernel
def t5881 : CertTree := (.dual 100 [(1,p 0x5cb3989a26922082),(9,p 0x4c839879a5922082),(2,p 0x44739869a38e1882),(7,p 0x44739869638e1882),(2,p 0x3c739869638a1082)] [])
theorem t5881_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,4,6,5,3] [] [] t5881 = true := by
  decide +kernel
def t5880 : CertTree := (.conflictDup 5 7 9 11)
theorem t5880_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,4,0,5,3] [] [] t5880 = true := by
  decide +kernel
def t5879 : CertTree := (.conflictDup 4 6 9 11)
theorem t5879_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,4,0,5,3] [] [] t5879 = true := by
  decide +kernel
def t5878 : CertTree := (.branch false t13296 [(1,t13297),(2,t13298),(4,t13299),(6,t13300),(8,t13301)])
theorem t5878_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,4,0,5,3] [] [] t5878 = true := by
  dsimp only [t5878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13296_ok,t13297_ok,t13298_ok,t13299_ok,t13300_ok,t13301_ok]
  decide +kernel
def t5877 : CertTree := (.branch false t13290 [(1,t13291),(3,t13292),(4,t13293),(6,t13294),(8,t13295)])
theorem t5877_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,4,0,5,3] [] [] t5877 = true := by
  dsimp only [t5877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13290_ok,t13291_ok,t13292_ok,t13293_ok,t13294_ok,t13295_ok]
  decide +kernel
def t5876 : CertTree := (.advance 0 2 t13289)
theorem t5876_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,4,0,5,3] [] [] t5876 = true := by
  dsimp only [t5876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13289_ok]
  decide +kernel
def t5875 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t5875_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,4,0,5,3] [6] [] t5875 = true := by
  decide +kernel
def t5874 : CertTree := (.advance 4 6 t13288)
theorem t5874_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,4,0,6,3] [] [] t5874 = true := by
  dsimp only [t5874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13288_ok]
  decide +kernel
def t5873 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc20e51a6922082),(1,p 0x2d4a0a1082)] [])
theorem t5873_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,4,6,0,3] [] [] t5873 = true := by
  decide +kernel
def t5872 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e25261e6962882),(1,p 0xbae5a5025271a5922082),(2,p 0x5d72d281a4922082),(3,p 0x172d291638e1882),(1,p 0x5a9410840a1082)] [])
theorem t5872_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,6,4,0,0,3] [] [] t5872 = true := by
  decide +kernel
def t5871 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t5871_ok : checkTreeNode 12 85 7 [1,0,0,6,5,2,0,4,0,0,3] [] [] t5871 = true := by
  decide +kernel
def t5870 : CertTree := (.dual 8 [(1,p 0x2eb96941324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t5870_ok : checkTreeNode 12 85 7 [1,0,6,0,5,2,0,4,0,0,3] [] [] t5870 = true := by
  decide +kernel
def t5869 : CertTree := (.conflictDup 0 2 4 6)
theorem t5869_ok : checkTreeNode 12 85 7 [1,6,0,0,5,2,0,4,0,0,3] [] [] t5869 = true := by
  decide +kernel
def t5868 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t5868_ok : checkTreeNode 12 85 7 [1,0,0,0,5,2,0,4,0,0,3] [6] [] t5868 = true := by
  decide +kernel
def t5867 : CertTree := (.branch false t13282 [(1,t13283),(2,t13284),(4,t13285),(6,t13286),(8,t13287)])
theorem t5867_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,4,0,6,3] [] [] t5867 = true := by
  dsimp only [t5867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13282_ok,t13283_ok,t13284_ok,t13285_ok,t13286_ok,t13287_ok]
  decide +kernel
def t5866 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5866_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,4,6,0,3] [] [] t5866 = true := by
  decide +kernel
def t5865 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5865_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,6,4,0,0,3] [] [] t5865 = true := by
  decide +kernel
def t5864 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t5864_ok : checkTreeNode 12 85 7 [1,0,0,5,6,2,0,4,0,0,3] [] [] t5864 = true := by
  decide +kernel
def t5863 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t5863_ok : checkTreeNode 12 85 7 [1,0,6,5,0,2,0,4,0,0,3] [] [] t5863 = true := by
  decide +kernel
def t5862 : CertTree := (.advance 0 2 t13281)
theorem t5862_ok : checkTreeNode 12 85 7 [1,6,0,5,0,2,0,4,0,0,3] [] [] t5862 = true := by
  dsimp only [t5862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13281_ok]
  decide +kernel
def t5861 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t5861_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,4,0,0,3] [6] [] t5861 = true := by
  decide +kernel
def t2169 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2169_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,4,0,3] [5] [] t2169 = true := by
  decide +kernel
def t2168 : CertTree := (.branch false t5875 [(1,t5876),(2,t5877),(3,t5878),(4,t5879),(6,t5880),(8,t5881)])
theorem t2168_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,0,5,3] [] [] t2168 = true := by
  dsimp only [t2168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5875_ok,t5876_ok,t5877_ok,t5878_ok,t5879_ok,t5880_ok,t5881_ok]
  decide +kernel
def t2167 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2167_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,5,0,3] [] [] t2167 = true := by
  decide +kernel
def t2166 : CertTree := (.dual 10002 [(174,p 0x5d72d2816938b4989a289e3882),(283,p 0x5d72d2816938b49889e6922082),(608,p 0x5d729281293894988964922082),(87,p 0x5c94a459248e1882),(1022,p 0x16a50b10840a1082),(87,p 0x5a9410840a1082)] [])
theorem t2166_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,4,0,0,3] [] [] t2166 = true := by
  decide +kernel
def t2165 : CertTree := (.branch false t5868 [(1,t5869),(2,t5870),(3,t5871),(6,t5872),(8,t5873),(9,t5874)])
theorem t2165_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,4,0,0,3] [] [] t2165 = true := by
  dsimp only [t2165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5868_ok,t5869_ok,t5870_ok,t5871_ok,t5872_ok,t5873_ok,t5874_ok]
  decide +kernel
def t2164 : CertTree := (.branch false t5861 [(1,t5862),(2,t5863),(4,t5864),(6,t5865),(8,t5866),(9,t5867)])
theorem t2164_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,4,0,0,3] [] [] t2164 = true := by
  dsimp only [t2164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5861_ok,t5862_ok,t5863_ok,t5864_ok,t5865_ok,t5866_ok,t5867_ok]
  decide +kernel
end Pure12L85
