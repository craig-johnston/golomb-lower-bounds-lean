import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210992 : CertTree := (.conflictDup 0 4 8 11)
theorem t210992_ok : checkTreeNode 12 85 18 [1,3,12,10,13,5,6,8,17,7,2] [] [] t210992 = true := by
  decide +kernel
def t210991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210991_ok : checkTreeNode 12 85 18 [1,3,12,10,13,5,6,8,0,7,2] [17] [] t210991 = true := by
  decide +kernel
def t210456 : CertTree := (.branch false t210991 [(8,t210992)])
theorem t210456_ok : checkTreeNode 12 85 17 [1,3,12,10,13,5,6,8,0,7,2] [] [] t210456 = true := by
  dsimp only [t210456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210991_ok,t210992_ok]
  decide +kernel
def t208980 : CertTree := (.advance 0 3 t210456)
theorem t208980_ok : checkTreeNode 12 85 16 [1,3,12,10,13,5,6,8,0,7,2] [] [] t208980 = true := by
  dsimp only [t208980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210456_ok]
  decide +kernel
def t208979 : CertTree := (.conflictDup 3 7 7 11)
theorem t208979_ok : checkTreeNode 12 85 16 [1,3,0,12,9,5,6,7,15,8,2] [] [] t208979 = true := by
  decide +kernel
def t208978 : CertTree := (.conflictDup 1 3 5 8)
theorem t208978_ok : checkTreeNode 12 85 16 [1,3,15,12,9,5,6,7,0,8,2] [] [] t208978 = true := by
  decide +kernel
def t208977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208977_ok : checkTreeNode 12 85 16 [1,3,0,12,9,5,6,7,0,8,2] [15] [] t208977 = true := by
  decide +kernel
def t204273 : CertTree := (.advance 1 3 t208980)
theorem t204273_ok : checkTreeNode 12 85 15 [1,3,12,10,13,5,6,8,0,7,2] [] [] t204273 = true := by
  dsimp only [t204273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208980_ok]
  decide +kernel
def t204272 : CertTree := (.conflictDup 5 8 8 10)
theorem t204272_ok : checkTreeNode 12 85 15 [1,3,0,12,8,5,6,10,14,7,2] [] [] t204272 = true := by
  decide +kernel
def t204271 : CertTree := (.conflictDup 1 4 4 8)
theorem t204271_ok : checkTreeNode 12 85 15 [1,3,14,12,8,5,6,10,0,7,2] [] [] t204271 = true := by
  decide +kernel
def t204270 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204270_ok : checkTreeNode 12 85 15 [1,3,0,12,8,5,6,10,0,7,2] [14] [] t204270 = true := by
  decide +kernel
def t204269 : CertTree := (.branch false t208977 [(2,t208978),(8,t208979)])
theorem t204269_ok : checkTreeNode 12 85 15 [1,3,0,12,9,5,6,7,0,8,2] [] [] t204269 = true := by
  dsimp only [t204269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208977_ok,t208978_ok,t208979_ok]
  decide +kernel
def t204268 : CertTree := (.conflictDup 4 6 7 9)
theorem t204268_ok : checkTreeNode 12 85 15 [1,3,0,9,14,5,6,7,12,8,2] [] [] t204268 = true := by
  decide +kernel
def t204267 : CertTree := (.conflictDup 0 4 7 10)
theorem t204267_ok : checkTreeNode 12 85 15 [1,3,14,9,0,5,6,7,12,8,2] [] [] t204267 = true := by
  decide +kernel
def t204266 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204266_ok : checkTreeNode 12 85 15 [1,3,0,9,0,5,6,7,12,8,2] [14] [] t204266 = true := by
  decide +kernel
def t204265 : CertTree := (.conflictDup 3 5 7 9)
theorem t204265_ok : checkTreeNode 12 85 15 [1,3,0,9,12,5,6,7,14,8,2] [] [] t204265 = true := by
  decide +kernel
def t204264 : CertTree := (.conflictDup 0 3 5 8)
theorem t204264_ok : checkTreeNode 12 85 15 [1,3,14,9,12,5,6,7,0,8,2] [] [] t204264 = true := by
  decide +kernel
def t204263 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204263_ok : checkTreeNode 12 85 15 [1,3,0,9,12,5,6,7,0,8,2] [14] [] t204263 = true := by
  decide +kernel
def t204262 : CertTree := (.conflictDup 1 4 8 11)
theorem t204262_ok : checkTreeNode 12 85 15 [1,3,12,9,0,5,6,7,14,8,2] [] [] t204262 = true := by
  decide +kernel
def t204261 : CertTree := (.conflictDup 0 4 4 7)
theorem t204261_ok : checkTreeNode 12 85 15 [1,3,12,9,14,5,6,7,0,8,2] [] [] t204261 = true := by
  decide +kernel
def t204260 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204260_ok : checkTreeNode 12 85 15 [1,3,12,9,0,5,6,7,0,8,2] [14] [] t204260 = true := by
  decide +kernel
def t204259 : CertTree := (.conflictDup 3 7 7 10)
theorem t204259_ok : checkTreeNode 12 85 15 [1,3,0,13,7,5,6,14,9,8,2] [] [] t204259 = true := by
  decide +kernel
def t204258 : CertTree := (.conflictDup 1 3 8 10)
theorem t204258_ok : checkTreeNode 12 85 15 [1,3,14,13,7,5,6,0,9,8,2] [] [] t204258 = true := by
  decide +kernel
def t204257 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204257_ok : checkTreeNode 12 85 15 [1,3,0,13,7,5,6,0,9,8,2] [14] [] t204257 = true := by
  decide +kernel
def t204256 : CertTree := (.conflictDup 3 5 8 10)
theorem t204256_ok : checkTreeNode 12 85 15 [1,3,0,14,7,5,6,9,13,8,2] [] [] t204256 = true := by
  decide +kernel
def t204255 : CertTree := (.conflictDup 0 3 4 7)
theorem t204255_ok : checkTreeNode 12 85 15 [1,3,14,0,7,5,6,9,13,8,2] [] [] t204255 = true := by
  decide +kernel
def t204254 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t204254_ok : checkTreeNode 12 85 15 [1,3,0,0,7,5,6,9,13,8,2] [14] [] t204254 = true := by
  decide +kernel
def t204253 : CertTree := (.conflictDup 5 8 8 11)
theorem t204253_ok : checkTreeNode 12 85 15 [1,3,0,9,7,5,6,13,14,8,2] [] [] t204253 = true := by
  decide +kernel
def t204252 : CertTree := (.conflictDup 0 3 4 7)
theorem t204252_ok : checkTreeNode 12 85 15 [1,3,14,9,7,5,6,13,0,8,2] [] [] t204252 = true := by
  decide +kernel
def t204251 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204251_ok : checkTreeNode 12 85 15 [1,3,0,9,7,5,6,13,0,8,2] [14] [] t204251 = true := by
  decide +kernel
def t192864 : CertTree := (.conflictDup 3 5 7 10)
theorem t192864_ok : checkTreeNode 12 85 14 [1,3,0,12,13,5,6,10,8,7,2] [] [] t192864 = true := by
  decide +kernel
def t192863 : CertTree := (.conflictDup 0 3 8 11)
theorem t192863_ok : checkTreeNode 12 85 14 [1,3,13,12,0,5,6,10,8,7,2] [] [] t192863 = true := by
  decide +kernel
def t192862 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192862_ok : checkTreeNode 12 85 14 [1,3,0,12,0,5,6,10,8,7,2] [13] [] t192862 = true := by
  decide +kernel
def t192861 : CertTree := (.conflictDup 4 6 6 8)
theorem t192861_ok : checkTreeNode 12 85 14 [1,3,0,10,13,5,6,12,8,7,2] [] [] t192861 = true := by
  decide +kernel
def t192860 : CertTree := (.conflictDup 0 3 8 11)
theorem t192860_ok : checkTreeNode 12 85 14 [1,3,13,10,0,5,6,12,8,7,2] [] [] t192860 = true := by
  decide +kernel
def t192859 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192859_ok : checkTreeNode 12 85 14 [1,3,0,10,0,5,6,12,8,7,2] [13] [] t192859 = true := by
  decide +kernel
def t192858 : CertTree := (.conflictDup 3 5 8 11)
theorem t192858_ok : checkTreeNode 12 85 14 [1,3,0,12,10,5,6,8,13,7,2] [] [] t192858 = true := by
  decide +kernel
def t192857 : CertTree := (.conflictDup 0 4 4 8)
theorem t192857_ok : checkTreeNode 12 85 14 [1,3,13,12,10,5,6,8,0,7,2] [] [] t192857 = true := by
  decide +kernel
def t192856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192856_ok : checkTreeNode 12 85 14 [1,3,0,12,10,5,6,8,0,7,2] [13] [] t192856 = true := by
  decide +kernel
def t192855 : CertTree := (.conflictDup 3 5 8 11)
theorem t192855_ok : checkTreeNode 12 85 14 [1,3,0,10,12,5,6,8,13,7,2] [] [] t192855 = true := by
  decide +kernel
def t192854 : CertTree := (.conflictDup 2 4 4 7)
theorem t192854_ok : checkTreeNode 12 85 14 [1,3,13,10,12,5,6,8,0,7,2] [] [] t192854 = true := by
  decide +kernel
def t192853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192853_ok : checkTreeNode 12 85 14 [1,3,0,10,12,5,6,8,0,7,2] [13] [] t192853 = true := by
  decide +kernel
def t192852 : CertTree := (.conflictDup 2 4 8 11)
theorem t192852_ok : checkTreeNode 12 85 14 [1,3,12,10,0,5,6,8,13,7,2] [] [] t192852 = true := by
  decide +kernel
def t192851 : CertTree := (.advance 6 8 t204273)
theorem t192851_ok : checkTreeNode 12 85 14 [1,3,12,10,13,5,6,8,0,7,2] [] [] t192851 = true := by
  dsimp only [t192851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204273_ok]
  decide +kernel
def t192850 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192850_ok : checkTreeNode 12 85 14 [1,3,12,10,0,5,6,8,0,7,2] [13] [] t192850 = true := by
  decide +kernel
def t192849 : CertTree := (.branch false t204270 [(2,t204271),(8,t204272)])
theorem t192849_ok : checkTreeNode 12 85 14 [1,3,0,12,8,5,6,10,0,7,2] [] [] t192849 = true := by
  dsimp only [t192849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204270_ok,t204271_ok,t204272_ok]
  decide +kernel
def t192848 : CertTree := (.conflictDup 4 6 6 8)
theorem t192848_ok : checkTreeNode 12 85 14 [1,3,0,8,13,5,6,12,10,7,2] [] [] t192848 = true := by
  decide +kernel
def t192847 : CertTree := (.conflictDup 0 3 8 10)
theorem t192847_ok : checkTreeNode 12 85 14 [1,3,13,8,0,5,6,12,10,7,2] [] [] t192847 = true := by
  decide +kernel
def t192846 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192846_ok : checkTreeNode 12 85 14 [1,3,0,8,0,5,6,12,10,7,2] [13] [] t192846 = true := by
  decide +kernel
def t192845 : CertTree := (.conflictDup 6 8 8 11)
theorem t192845_ok : checkTreeNode 12 85 14 [1,3,12,8,0,5,6,13,10,7,2] [] [] t192845 = true := by
  decide +kernel
def t192844 : CertTree := (.conflictDup 0 4 4 7)
theorem t192844_ok : checkTreeNode 12 85 14 [1,3,12,8,13,5,6,0,10,7,2] [] [] t192844 = true := by
  decide +kernel
def t192843 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t192843_ok : checkTreeNode 12 85 14 [1,3,12,8,0,5,6,0,10,7,2] [13] [] t192843 = true := by
  decide +kernel
def t192842 : CertTree := (.conflictDup 3 5 8 10)
theorem t192842_ok : checkTreeNode 12 85 14 [1,3,0,8,12,5,6,10,13,7,2] [] [] t192842 = true := by
  decide +kernel
def t192841 : CertTree := (.conflictDup 1 3 6 8)
theorem t192841_ok : checkTreeNode 12 85 14 [1,3,13,8,12,5,6,10,0,7,2] [] [] t192841 = true := by
  decide +kernel
def t192840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192840_ok : checkTreeNode 12 85 14 [1,3,0,8,12,5,6,10,0,7,2] [13] [] t192840 = true := by
  decide +kernel
def t192839 : CertTree := (.conflictDup 3 6 7 10)
theorem t192839_ok : checkTreeNode 12 85 14 [1,3,0,13,9,5,6,12,7,8,2] [] [] t192839 = true := by
  decide +kernel
def t192838 : CertTree := (.conflictDup 0 3 8 11)
theorem t192838_ok : checkTreeNode 12 85 14 [1,3,13,0,9,5,6,12,7,8,2] [] [] t192838 = true := by
  decide +kernel
def t192837 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192837_ok : checkTreeNode 12 85 14 [1,3,0,0,9,5,6,12,7,8,2] [13] [] t192837 = true := by
  decide +kernel
def t192836 : CertTree := (.conflictDup 4 7 7 9)
theorem t192836_ok : checkTreeNode 12 85 14 [1,3,0,12,9,5,6,13,7,8,2] [] [] t192836 = true := by
  decide +kernel
def t192835 : CertTree := (.conflictDup 0 3 8 11)
theorem t192835_ok : checkTreeNode 12 85 14 [1,3,13,12,9,5,6,0,7,8,2] [] [] t192835 = true := by
  decide +kernel
def t192834 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192834_ok : checkTreeNode 12 85 14 [1,3,0,12,9,5,6,0,7,8,2] [13] [] t192834 = true := by
  decide +kernel
def t192833 : CertTree := (.conflictDup 3 6 7 10)
theorem t192833_ok : checkTreeNode 12 85 14 [1,3,0,9,13,5,6,12,7,8,2] [] [] t192833 = true := by
  decide +kernel
def t192832 : CertTree := (.conflictDup 0 3 8 11)
theorem t192832_ok : checkTreeNode 12 85 14 [1,3,13,9,0,5,6,12,7,8,2] [] [] t192832 = true := by
  decide +kernel
def t192831 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192831_ok : checkTreeNode 12 85 14 [1,3,0,9,0,5,6,12,7,8,2] [13] [] t192831 = true := by
  decide +kernel
def t192830 : CertTree := (.advance 4 6 t204269)
theorem t192830_ok : checkTreeNode 12 85 14 [1,3,0,12,9,5,6,7,0,8,2] [] [] t192830 = true := by
  dsimp only [t192830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204269_ok]
  decide +kernel
def t192829 : CertTree := (.branch false t204266 [(2,t204267),(4,t204268)])
theorem t192829_ok : checkTreeNode 12 85 14 [1,3,0,9,0,5,6,7,12,8,2] [] [] t192829 = true := by
  dsimp only [t192829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204266_ok,t204267_ok,t204268_ok]
  decide +kernel
def t192828 : CertTree := (.branch false t204263 [(2,t204264),(8,t204265)])
theorem t192828_ok : checkTreeNode 12 85 14 [1,3,0,9,12,5,6,7,0,8,2] [] [] t192828 = true := by
  dsimp only [t192828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204263_ok,t204264_ok,t204265_ok]
  decide +kernel
def t192827 : CertTree := (.branch false t204260 [(4,t204261),(8,t204262)])
theorem t192827_ok : checkTreeNode 12 85 14 [1,3,12,9,0,5,6,7,0,8,2] [] [] t192827 = true := by
  dsimp only [t192827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204260_ok,t204261_ok,t204262_ok]
  decide +kernel
def t192826 : CertTree := (.conflictDup 6 8 8 11)
theorem t192826_ok : checkTreeNode 12 85 14 [1,3,0,0,7,5,6,13,9,8,2] [] [] t192826 = true := by
  decide +kernel
def t192825 : CertTree := (.branch false t204257 [(2,t204258),(7,t204259)])
theorem t192825_ok : checkTreeNode 12 85 14 [1,3,0,13,7,5,6,0,9,8,2] [] [] t192825 = true := by
  dsimp only [t192825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204257_ok,t204258_ok,t204259_ok]
  decide +kernel
def t192824 : CertTree := (.conflictDup 0 3 8 10)
theorem t192824_ok : checkTreeNode 12 85 14 [1,3,13,0,7,5,6,0,9,8,2] [] [] t192824 = true := by
  decide +kernel
def t192823 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t192823_ok : checkTreeNode 12 85 14 [1,3,0,0,7,5,6,0,9,8,2] [13] [] t192823 = true := by
  decide +kernel
def t192822 : CertTree := (.branch false t204254 [(2,t204255),(3,t204256)])
theorem t192822_ok : checkTreeNode 12 85 14 [1,3,0,0,7,5,6,9,13,8,2] [] [] t192822 = true := by
  dsimp only [t192822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204254_ok,t204255_ok,t204256_ok]
  decide +kernel
def t192821 : CertTree := (.conflictDup 3 5 5 8)
theorem t192821_ok : checkTreeNode 12 85 14 [1,3,0,13,7,5,6,9,0,8,2] [] [] t192821 = true := by
  decide +kernel
def t192820 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t192820_ok : checkTreeNode 12 85 14 [1,3,13,0,7,5,6,9,0,8,2] [] [] t192820 = true := by
  decide +kernel
def t192819 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t192819_ok : checkTreeNode 12 85 14 [1,3,0,0,7,5,6,9,0,8,2] [13] [] t192819 = true := by
  decide +kernel
def t192818 : CertTree := (.conflictDup 3 6 8 10)
theorem t192818_ok : checkTreeNode 12 85 14 [1,3,0,9,7,5,6,0,13,8,2] [] [] t192818 = true := by
  decide +kernel
def t192817 : CertTree := (.branch false t204251 [(2,t204252),(8,t204253)])
theorem t192817_ok : checkTreeNode 12 85 14 [1,3,0,9,7,5,6,13,0,8,2] [] [] t192817 = true := by
  dsimp only [t192817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204251_ok,t204252_ok,t204253_ok]
  decide +kernel
def t192816 : CertTree := (.conflictDup 1 3 3 5)
theorem t192816_ok : checkTreeNode 12 85 14 [1,3,13,9,7,5,6,0,0,8,2] [] [] t192816 = true := by
  decide +kernel
def t192815 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t192815_ok : checkTreeNode 12 85 14 [1,3,0,9,7,5,6,0,0,8,2] [13] [] t192815 = true := by
  decide +kernel
def t192814 : CertTree := (.conflictDup 3 7 7 11)
theorem t192814_ok : checkTreeNode 12 85 14 [1,3,0,7,13,5,6,12,9,8,2] [] [] t192814 = true := by
  decide +kernel
def t192813 : CertTree := (.conflictDup 0 3 8 10)
theorem t192813_ok : checkTreeNode 12 85 14 [1,3,13,7,0,5,6,12,9,8,2] [] [] t192813 = true := by
  decide +kernel
def t192812 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192812_ok : checkTreeNode 12 85 14 [1,3,0,7,0,5,6,12,9,8,2] [13] [] t192812 = true := by
  decide +kernel
def t192811 : CertTree := (.conflictDup 4 7 8 11)
theorem t192811_ok : checkTreeNode 12 85 14 [1,3,0,7,12,5,6,9,13,8,2] [] [] t192811 = true := by
  decide +kernel
def t192810 : CertTree := (.conflictDup 2 4 5 8)
theorem t192810_ok : checkTreeNode 12 85 14 [1,3,13,7,12,5,6,9,0,8,2] [] [] t192810 = true := by
  decide +kernel
def t192809 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192809_ok : checkTreeNode 12 85 14 [1,3,0,7,12,5,6,9,0,8,2] [13] [] t192809 = true := by
  decide +kernel
def t192808 : CertTree := (.conflictDup 5 8 8 11)
theorem t192808_ok : checkTreeNode 12 85 14 [1,3,0,7,9,5,6,12,13,8,2] [] [] t192808 = true := by
  decide +kernel
def t192807 : CertTree := (.conflictDup 1 4 5 8)
theorem t192807_ok : checkTreeNode 12 85 14 [1,3,13,7,9,5,6,12,0,8,2] [] [] t192807 = true := by
  decide +kernel
def t192806 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192806_ok : checkTreeNode 12 85 14 [1,3,0,7,9,5,6,12,0,8,2] [13] [] t192806 = true := by
  decide +kernel
def t169481 : CertTree := (.conflictDup 4 6 8 11)
theorem t169481_ok : checkTreeNode 12 85 13 [1,3,0,0,12,5,6,10,8,7,2] [] [] t169481 = true := by
  decide +kernel
def t169480 : CertTree := (.branch false t192862 [(2,t192863),(4,t192864)])
theorem t169480_ok : checkTreeNode 12 85 13 [1,3,0,12,0,5,6,10,8,7,2] [] [] t169480 = true := by
  dsimp only [t169480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192862_ok,t192863_ok,t192864_ok]
  decide +kernel
def t169479 : CertTree := (.conflictDup 1 3 8 10)
theorem t169479_ok : checkTreeNode 12 85 13 [1,3,12,0,0,5,6,10,8,7,2] [] [] t169479 = true := by
  decide +kernel
def t169478 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t169478_ok : checkTreeNode 12 85 13 [1,3,0,0,0,5,6,10,8,7,2] [12] [] t169478 = true := by
  decide +kernel
def t169477 : CertTree := (.branch false t192859 [(2,t192860),(4,t192861)])
theorem t169477_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,12,8,7,2] [] [] t169477 = true := by
  dsimp only [t169477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192859_ok,t192860_ok,t192861_ok]
  decide +kernel
def t169476 : CertTree := (.conflictDup 4 6 8 11)
theorem t169476_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,6,0,8,7,2] [] [] t169476 = true := by
  decide +kernel
def t169475 : CertTree := (.conflictDup 1 3 8 10)
theorem t169475_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,6,0,8,7,2] [] [] t169475 = true := by
  decide +kernel
def t169474 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169474_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,0,8,7,2] [12] [] t169474 = true := by
  decide +kernel
def t169473 : CertTree := (.conflictDup 4 7 8 11)
theorem t169473_ok : checkTreeNode 12 85 13 [1,3,0,0,10,5,6,8,12,7,2] [] [] t169473 = true := by
  decide +kernel
def t169472 : CertTree := (.branch false t192856 [(2,t192857),(8,t192858)])
theorem t169472_ok : checkTreeNode 12 85 13 [1,3,0,12,10,5,6,8,0,7,2] [] [] t169472 = true := by
  dsimp only [t169472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192856_ok,t192857_ok,t192858_ok]
  decide +kernel
def t169471 : CertTree := (.conflictDup 1 3 4 6)
theorem t169471_ok : checkTreeNode 12 85 13 [1,3,12,0,10,5,6,8,0,7,2] [] [] t169471 = true := by
  decide +kernel
def t169470 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169470_ok : checkTreeNode 12 85 13 [1,3,0,0,10,5,6,8,0,7,2] [12] [] t169470 = true := by
  decide +kernel
def t169469 : CertTree := (.conflictDup 5 8 8 10)
theorem t169469_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,8,12,7,2] [] [] t169469 = true := by
  decide +kernel
def t169468 : CertTree := (.branch false t192853 [(2,t192854),(8,t192855)])
theorem t169468_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,6,8,0,7,2] [] [] t169468 = true := by
  dsimp only [t169468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192853_ok,t192854_ok,t192855_ok]
  decide +kernel
def t169467 : CertTree := (.branch false t192850 [(4,t192851),(8,t192852)])
theorem t169467_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,6,8,0,7,2] [] [] t169467 = true := by
  dsimp only [t169467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192850_ok,t192851_ok,t192852_ok]
  decide +kernel
def t169466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169466_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,6,8,0,7,2] [12] [] t169466 = true := by
  decide +kernel
def t169465 : CertTree := (.conflictDup 5 8 8 11)
theorem t169465_ok : checkTreeNode 12 85 13 [1,3,0,0,8,5,6,10,12,7,2] [] [] t169465 = true := by
  decide +kernel
def t169464 : CertTree := (.advance 4 6 t192849)
theorem t169464_ok : checkTreeNode 12 85 13 [1,3,0,12,8,5,6,10,0,7,2] [] [] t169464 = true := by
  dsimp only [t169464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192849_ok]
  decide +kernel
def t169463 : CertTree := (.conflictDup 0 3 6 8)
theorem t169463_ok : checkTreeNode 12 85 13 [1,3,12,0,8,5,6,10,0,7,2] [] [] t169463 = true := by
  decide +kernel
def t169462 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169462_ok : checkTreeNode 12 85 13 [1,3,0,0,8,5,6,10,0,7,2] [12] [] t169462 = true := by
  decide +kernel
def t169461 : CertTree := (.conflictDup 4 7 8 10)
theorem t169461_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,6,0,12,7,2] [] [] t169461 = true := by
  decide +kernel
def t169460 : CertTree := (.conflictDup 3 5 6 8)
theorem t169460_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,6,12,0,7,2] [] [] t169460 = true := by
  decide +kernel
def t169459 : CertTree := (.dual 5 [(1,p 0x1744841c420c),(2,p 0x264210)] [])
theorem t169459_ok : checkTreeNode 12 85 13 [1,3,12,10,8,5,6,0,0,7,2] [] [] t169459 = true := by
  decide +kernel
def t169458 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169458_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,6,0,0,7,2] [12] [] t169458 = true := by
  decide +kernel
def t169457 : CertTree := (.branch false t192846 [(2,t192847),(4,t192848)])
theorem t169457_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,12,10,7,2] [] [] t169457 = true := by
  dsimp only [t169457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192846_ok,t192847_ok,t192848_ok]
  decide +kernel
def t169456 : CertTree := (.conflictDup 4 6 8 10)
theorem t169456_ok : checkTreeNode 12 85 13 [1,3,0,8,12,5,6,0,10,7,2] [] [] t169456 = true := by
  decide +kernel
def t169455 : CertTree := (.branch false t192843 [(4,t192844),(7,t192845)])
theorem t169455_ok : checkTreeNode 12 85 13 [1,3,12,8,0,5,6,0,10,7,2] [] [] t169455 = true := by
  dsimp only [t169455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192843_ok,t192844_ok,t192845_ok]
  decide +kernel
def t169454 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169454_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,0,10,7,2] [12] [] t169454 = true := by
  decide +kernel
def t169453 : CertTree := (.conflictDup 5 8 8 11)
theorem t169453_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,10,12,7,2] [] [] t169453 = true := by
  decide +kernel
def t169452 : CertTree := (.branch false t192840 [(2,t192841),(8,t192842)])
theorem t169452_ok : checkTreeNode 12 85 13 [1,3,0,8,12,5,6,10,0,7,2] [] [] t169452 = true := by
  dsimp only [t169452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192840_ok,t192841_ok,t192842_ok]
  decide +kernel
def t169451 : CertTree := (.conflictDup 0 3 6 8)
theorem t169451_ok : checkTreeNode 12 85 13 [1,3,12,8,0,5,6,10,0,7,2] [] [] t169451 = true := by
  decide +kernel
def t169450 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169450_ok : checkTreeNode 12 85 13 [1,3,0,8,0,5,6,10,0,7,2] [12] [] t169450 = true := by
  decide +kernel
def t169449 : CertTree := (.conflictDup 4 7 8 11)
theorem t169449_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,0,12,7,2] [] [] t169449 = true := by
  decide +kernel
def t169448 : CertTree := (.conflictDup 3 5 6 8)
theorem t169448_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,12,0,7,2] [] [] t169448 = true := by
  decide +kernel
def t169447 : CertTree := (.conflictDup 1 3 4 6)
theorem t169447_ok : checkTreeNode 12 85 13 [1,3,12,8,10,5,6,0,0,7,2] [] [] t169447 = true := by
  decide +kernel
def t169446 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169446_ok : checkTreeNode 12 85 13 [1,3,0,8,10,5,6,0,0,7,2] [12] [] t169446 = true := by
  decide +kernel
def t169445 : CertTree := (.branch false t192837 [(2,t192838),(3,t192839)])
theorem t169445_ok : checkTreeNode 12 85 13 [1,3,0,0,9,5,6,12,7,8,2] [] [] t169445 = true := by
  dsimp only [t169445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192837_ok,t192838_ok,t192839_ok]
  decide +kernel
def t169444 : CertTree := (.branch false t192834 [(2,t192835),(7,t192836)])
theorem t169444_ok : checkTreeNode 12 85 13 [1,3,0,12,9,5,6,0,7,8,2] [] [] t169444 = true := by
  dsimp only [t169444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192834_ok,t192835_ok,t192836_ok]
  decide +kernel
def t169443 : CertTree := (.conflictDup 1 3 8 10)
theorem t169443_ok : checkTreeNode 12 85 13 [1,3,12,0,9,5,6,0,7,8,2] [] [] t169443 = true := by
  decide +kernel
def t169442 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t169442_ok : checkTreeNode 12 85 13 [1,3,0,0,9,5,6,0,7,8,2] [12] [] t169442 = true := by
  decide +kernel
def t169441 : CertTree := (.branch false t192831 [(2,t192832),(4,t192833)])
theorem t169441_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,6,12,7,8,2] [] [] t169441 = true := by
  dsimp only [t169441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192831_ok,t192832_ok,t192833_ok]
  decide +kernel
def t169440 : CertTree := (.conflictDup 4 6 8 11)
theorem t169440_ok : checkTreeNode 12 85 13 [1,3,0,9,12,5,6,0,7,8,2] [] [] t169440 = true := by
  decide +kernel
def t169439 : CertTree := (.conflictDup 1 3 8 10)
theorem t169439_ok : checkTreeNode 12 85 13 [1,3,12,9,0,5,6,0,7,8,2] [] [] t169439 = true := by
  decide +kernel
def t169438 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169438_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,6,0,7,8,2] [12] [] t169438 = true := by
  decide +kernel
def t169437 : CertTree := (.conflictDup 4 7 8 10)
theorem t169437_ok : checkTreeNode 12 85 13 [1,3,0,0,9,5,6,7,12,8,2] [] [] t169437 = true := by
  decide +kernel
def t169436 : CertTree := (.advance 6 8 t192830)
theorem t169436_ok : checkTreeNode 12 85 13 [1,3,0,12,9,5,6,7,0,8,2] [] [] t169436 = true := by
  dsimp only [t169436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192830_ok]
  decide +kernel
def t169435 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t169435_ok : checkTreeNode 12 85 13 [1,3,12,0,9,5,6,7,0,8,2] [] [] t169435 = true := by
  decide +kernel
def t169434 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t169434_ok : checkTreeNode 12 85 13 [1,3,0,0,9,5,6,7,0,8,2] [12] [] t169434 = true := by
  decide +kernel
def t169433 : CertTree := (.advance 6 8 t192829)
theorem t169433_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,6,7,12,8,2] [] [] t169433 = true := by
  dsimp only [t169433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192829_ok]
  decide +kernel
def t169432 : CertTree := (.advance 6 8 t192828)
theorem t169432_ok : checkTreeNode 12 85 13 [1,3,0,9,12,5,6,7,0,8,2] [] [] t169432 = true := by
  dsimp only [t169432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192828_ok]
  decide +kernel
def t169431 : CertTree := (.advance 6 8 t192827)
theorem t169431_ok : checkTreeNode 12 85 13 [1,3,12,9,0,5,6,7,0,8,2] [] [] t169431 = true := by
  dsimp only [t169431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192827_ok]
  decide +kernel
def t169430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169430_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,6,7,0,8,2] [12] [] t169430 = true := by
  decide +kernel
def t169429 : CertTree := (.branch false t192823 [(2,t192824),(3,t192825),(7,t192826)])
theorem t169429_ok : checkTreeNode 12 85 13 [1,3,0,0,7,5,6,0,9,8,2] [] [] t169429 = true := by
  dsimp only [t169429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192823_ok,t192824_ok,t192825_ok,t192826_ok]
  decide +kernel
def t169428 : CertTree := (.branch false t192819 [(2,t192820),(3,t192821),(8,t192822)])
theorem t169428_ok : checkTreeNode 12 85 13 [1,3,0,0,7,5,6,9,0,8,2] [] [] t169428 = true := by
  dsimp only [t169428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192819_ok,t192820_ok,t192821_ok,t192822_ok]
  decide +kernel
def t169427 : CertTree := (.branch false t192815 [(2,t192816),(7,t192817),(8,t192818)])
theorem t169427_ok : checkTreeNode 12 85 13 [1,3,0,9,7,5,6,0,0,8,2] [] [] t169427 = true := by
  dsimp only [t169427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192815_ok,t192816_ok,t192817_ok,t192818_ok]
  decide +kernel
def t169426 : CertTree := (.branch false t192812 [(2,t192813),(4,t192814)])
theorem t169426_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,6,12,9,8,2] [] [] t169426 = true := by
  dsimp only [t169426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192812_ok,t192813_ok,t192814_ok]
  decide +kernel
def t169425 : CertTree := (.conflictDup 3 5 8 11)
theorem t169425_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,6,0,9,8,2] [] [] t169425 = true := by
  decide +kernel
def t169424 : CertTree := (.conflictDup 2 4 8 11)
theorem t169424_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,6,0,9,8,2] [] [] t169424 = true := by
  decide +kernel
def t169423 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t169423_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,6,0,9,8,2] [12] [] t169423 = true := by
  decide +kernel
def t169422 : CertTree := (.conflictDup 5 8 8 10)
theorem t169422_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,6,9,12,8,2] [] [] t169422 = true := by
  decide +kernel
def t169421 : CertTree := (.branch false t192809 [(2,t192810),(8,t192811)])
theorem t169421_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,6,9,0,8,2] [] [] t169421 = true := by
  dsimp only [t169421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192809_ok,t192810_ok,t192811_ok]
  decide +kernel
def t169420 : CertTree := (.conflictDup 1 3 6 8)
theorem t169420_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,6,9,0,8,2] [] [] t169420 = true := by
  decide +kernel
def t169419 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t169419_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,6,9,0,8,2] [12] [] t169419 = true := by
  decide +kernel
def t169418 : CertTree := (.conflictDup 4 7 8 10)
theorem t169418_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,6,0,12,8,2] [] [] t169418 = true := by
  decide +kernel
def t169417 : CertTree := (.branch false t192806 [(2,t192807),(8,t192808)])
theorem t169417_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,6,12,0,8,2] [] [] t169417 = true := by
  dsimp only [t169417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192806_ok,t192807_ok,t192808_ok]
  decide +kernel
def t169416 : CertTree := (.conflictDup 0 3 3 5)
theorem t169416_ok : checkTreeNode 12 85 13 [1,3,12,7,9,5,6,0,0,8,2] [] [] t169416 = true := by
  decide +kernel
def t169415 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t169415_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,6,0,0,8,2] [12] [] t169415 = true := by
  decide +kernel
def t134123 : CertTree := (.branch false t169478 [(2,t169479),(3,t169480),(4,t169481)])
theorem t134123_ok : checkTreeNode 12 85 12 [1,3,0,0,0,5,6,10,8,7,2] [] [] t134123 = true := by
  dsimp only [t134123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169478_ok,t169479_ok,t169480_ok,t169481_ok]
  decide +kernel
def t134122 : CertTree := (.branch false t169474 [(2,t169475),(4,t169476),(7,t169477)])
theorem t134122_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,6,0,8,7,2] [] [] t134122 = true := by
  dsimp only [t134122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169474_ok,t169475_ok,t169476_ok,t169477_ok]
  decide +kernel
def t134121 : CertTree := (.branch false t169470 [(2,t169471),(3,t169472),(8,t169473)])
theorem t134121_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,6,8,0,7,2] [] [] t134121 = true := by
  dsimp only [t134121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169470_ok,t169471_ok,t169472_ok,t169473_ok]
  decide +kernel
def t134120 : CertTree := (.branch false t169466 [(2,t169467),(4,t169468),(8,t169469)])
theorem t134120_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,6,8,0,7,2] [] [] t134120 = true := by
  dsimp only [t134120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169466_ok,t169467_ok,t169468_ok,t169469_ok]
  decide +kernel
def t134119 : CertTree := (.branch false t169462 [(2,t169463),(3,t169464),(8,t169465)])
theorem t134119_ok : checkTreeNode 12 85 12 [1,3,0,0,8,5,6,10,0,7,2] [] [] t134119 = true := by
  dsimp only [t134119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169462_ok,t169463_ok,t169464_ok,t169465_ok]
  decide +kernel
def t134118 : CertTree := (.branch false t169458 [(2,t169459),(7,t169460),(8,t169461)])
theorem t134118_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,6,0,0,7,2] [] [] t134118 = true := by
  dsimp only [t134118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169458_ok,t169459_ok,t169460_ok,t169461_ok]
  decide +kernel
def t134117 : CertTree := (.branch false t169454 [(2,t169455),(4,t169456),(7,t169457)])
theorem t134117_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,6,0,10,7,2] [] [] t134117 = true := by
  dsimp only [t134117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169454_ok,t169455_ok,t169456_ok,t169457_ok]
  decide +kernel
def t134116 : CertTree := (.branch false t169450 [(2,t169451),(4,t169452),(8,t169453)])
theorem t134116_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,6,10,0,7,2] [] [] t134116 = true := by
  dsimp only [t134116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169450_ok,t169451_ok,t169452_ok,t169453_ok]
  decide +kernel
def t134115 : CertTree := (.branch false t169446 [(2,t169447),(7,t169448),(8,t169449)])
theorem t134115_ok : checkTreeNode 12 85 12 [1,3,0,8,10,5,6,0,0,7,2] [] [] t134115 = true := by
  dsimp only [t134115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169446_ok,t169447_ok,t169448_ok,t169449_ok]
  decide +kernel
def t134114 : CertTree := (.branch false t169442 [(2,t169443),(3,t169444),(7,t169445)])
theorem t134114_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,6,0,7,8,2] [] [] t134114 = true := by
  dsimp only [t134114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169442_ok,t169443_ok,t169444_ok,t169445_ok]
  decide +kernel
def t134113 : CertTree := (.branch false t169438 [(2,t169439),(4,t169440),(7,t169441)])
theorem t134113_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,6,0,7,8,2] [] [] t134113 = true := by
  dsimp only [t134113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169438_ok,t169439_ok,t169440_ok,t169441_ok]
  decide +kernel
def t134112 : CertTree := (.branch false t169434 [(2,t169435),(3,t169436),(8,t169437)])
theorem t134112_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,6,7,0,8,2] [] [] t134112 = true := by
  dsimp only [t134112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169434_ok,t169435_ok,t169436_ok,t169437_ok]
  decide +kernel
def t134111 : CertTree := (.branch false t169430 [(2,t169431),(4,t169432),(8,t169433)])
theorem t134111_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,6,7,0,8,2] [] [] t134111 = true := by
  dsimp only [t134111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169430_ok,t169431_ok,t169432_ok,t169433_ok]
  decide +kernel
def t134110 : CertTree := (.advance 4 6 t169429)
theorem t134110_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,6,0,9,8,2] [] [] t134110 = true := by
  dsimp only [t134110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169429_ok]
  decide +kernel
def t134109 : CertTree := (.advance 4 6 t169428)
theorem t134109_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,6,9,0,8,2] [] [] t134109 = true := by
  dsimp only [t134109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169428_ok]
  decide +kernel
def t134108 : CertTree := (.advance 4 6 t169427)
theorem t134108_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,6,0,0,8,2] [] [] t134108 = true := by
  dsimp only [t134108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169427_ok]
  decide +kernel
def t134107 : CertTree := (.branch false t169423 [(2,t169424),(4,t169425),(7,t169426)])
theorem t134107_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,6,0,9,8,2] [] [] t134107 = true := by
  dsimp only [t134107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169423_ok,t169424_ok,t169425_ok,t169426_ok]
  decide +kernel
def t134106 : CertTree := (.branch false t169419 [(2,t169420),(4,t169421),(8,t169422)])
theorem t134106_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,6,9,0,8,2] [] [] t134106 = true := by
  dsimp only [t134106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169419_ok,t169420_ok,t169421_ok,t169422_ok]
  decide +kernel
def t134105 : CertTree := (.branch false t169415 [(2,t169416),(7,t169417),(8,t169418)])
theorem t134105_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,6,0,0,8,2] [] [] t134105 = true := by
  dsimp only [t134105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169415_ok,t169416_ok,t169417_ok,t169418_ok]
  decide +kernel
def t95878 : CertTree := (.advance 5 7 t134123)
theorem t95878_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,10,8,7,2] [] [] t95878 = true := by
  dsimp only [t95878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134123_ok]
  decide +kernel
def t95877 : CertTree := (.conflictDup 4 6 8 10)
theorem t95877_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,6,0,8,7,2] [] [] t95877 = true := by
  decide +kernel
def t95876 : CertTree := (.advance 5 7 t134122)
theorem t95876_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,6,0,8,7,2] [] [] t95876 = true := by
  dsimp only [t95876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134122_ok]
  decide +kernel
def t95875 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t95875_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,6,0,8,7,2] [] [] t95875 = true := by
  decide +kernel
def t95874 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t95874_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,0,8,7,2] [10] [] t95874 = true := by
  decide +kernel
def t95873 : CertTree := (.conflictDup 5 8 8 11)
theorem t95873_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,8,10,7,2] [] [] t95873 = true := by
  decide +kernel
def t95872 : CertTree := (.advance 5 7 t134121)
theorem t95872_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,6,8,0,7,2] [] [] t95872 = true := by
  dsimp only [t95872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134121_ok]
  decide +kernel
def t95871 : CertTree := (.advance 5 7 t134120)
theorem t95871_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,6,8,0,7,2] [] [] t95871 = true := by
  dsimp only [t95871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134120_ok]
  decide +kernel
def t95870 : CertTree := (.conflictDup 0 3 6 8)
theorem t95870_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,6,8,0,7,2] [] [] t95870 = true := by
  decide +kernel
def t95869 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t95869_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,6,8,0,7,2] [10] [] t95869 = true := by
  decide +kernel
def t95868 : CertTree := (.conflictDup 4 7 8 11)
theorem t95868_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,6,0,10,7,2] [] [] t95868 = true := by
  decide +kernel
def t95867 : CertTree := (.advance 5 7 t134119)
theorem t95867_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,6,10,0,7,2] [] [] t95867 = true := by
  dsimp only [t95867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134119_ok]
  decide +kernel
def t95866 : CertTree := (.advance 5 7 t134118)
theorem t95866_ok : checkTreeNode 12 85 11 [1,3,0,10,8,5,6,0,0,7,2] [] [] t95866 = true := by
  dsimp only [t95866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134118_ok]
  decide +kernel
def t95865 : CertTree := (.conflictDup 1 3 4 6)
theorem t95865_ok : checkTreeNode 12 85 11 [1,3,10,0,8,5,6,0,0,7,2] [] [] t95865 = true := by
  decide +kernel
def t95864 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95864_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,6,0,0,7,2] [10] [] t95864 = true := by
  decide +kernel
def t95863 : CertTree := (.advance 5 7 t134117)
theorem t95863_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,0,10,7,2] [] [] t95863 = true := by
  dsimp only [t95863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134117_ok]
  decide +kernel
def t95862 : CertTree := (.advance 5 7 t134116)
theorem t95862_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,10,0,7,2] [] [] t95862 = true := by
  dsimp only [t95862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134116_ok]
  decide +kernel
def t95861 : CertTree := (.advance 5 7 t134115)
theorem t95861_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,6,0,0,7,2] [] [] t95861 = true := by
  dsimp only [t95861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134115_ok]
  decide +kernel
def t95860 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t95860_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,6,0,0,7,2] [] [] t95860 = true := by
  decide +kernel
def t95859 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t95859_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,6,0,0,7,2] [10] [] t95859 = true := by
  decide +kernel
def t95858 : CertTree := (.advance 5 7 t134114)
theorem t95858_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,6,0,7,8,2] [] [] t95858 = true := by
  dsimp only [t95858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134114_ok]
  decide +kernel
def t95857 : CertTree := (.advance 5 7 t134113)
theorem t95857_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,6,0,7,8,2] [] [] t95857 = true := by
  dsimp only [t95857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134113_ok]
  decide +kernel
def t95856 : CertTree := (.conflictDup 4 7 8 11)
theorem t95856_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,6,0,7,10,2] [] [] t95856 = true := by
  decide +kernel
def t95855 : CertTree := (.conflictDup 3 5 7 9)
theorem t95855_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,6,10,7,0,2] [] [] t95855 = true := by
  decide +kernel
def t95854 : CertTree := (.conflictDup 2 4 4 7)
theorem t95854_ok : checkTreeNode 12 85 11 [1,3,10,9,8,5,6,0,7,0,2] [] [] t95854 = true := by
  decide +kernel
def t95853 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95853_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,6,0,7,0,2] [10] [] t95853 = true := by
  decide +kernel
def t95852 : CertTree := (.conflictDup 3 5 8 10)
theorem t95852_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,6,0,7,10,2] [] [] t95852 = true := by
  decide +kernel
def t95851 : CertTree := (.conflictDup 3 5 7 9)
theorem t95851_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,6,10,7,0,2] [] [] t95851 = true := by
  decide +kernel
def t95850 : CertTree := (.conflictDup 0 3 4 6)
theorem t95850_ok : checkTreeNode 12 85 11 [1,3,10,8,9,5,6,0,7,0,2] [] [] t95850 = true := by
  decide +kernel
def t95849 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95849_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,6,0,7,0,2] [10] [] t95849 = true := by
  decide +kernel
def t95848 : CertTree := (.advance 5 7 t134112)
theorem t95848_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,6,7,0,8,2] [] [] t95848 = true := by
  dsimp only [t95848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134112_ok]
  decide +kernel
def t95847 : CertTree := (.advance 5 7 t134111)
theorem t95847_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,6,7,0,8,2] [] [] t95847 = true := by
  dsimp only [t95847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134111_ok]
  decide +kernel
def t95846 : CertTree := (.advance 5 7 t134110)
theorem t95846_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,6,0,9,8,2] [] [] t95846 = true := by
  dsimp only [t95846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134110_ok]
  decide +kernel
def t95845 : CertTree := (.advance 5 7 t134109)
theorem t95845_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,6,9,0,8,2] [] [] t95845 = true := by
  dsimp only [t95845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134109_ok]
  decide +kernel
def t95844 : CertTree := (.advance 5 7 t134108)
theorem t95844_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,6,0,0,8,2] [] [] t95844 = true := by
  dsimp only [t95844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134108_ok]
  decide +kernel
def t95843 : CertTree := (.conflictDup 4 6 9 11)
theorem t95843_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,6,0,8,10,2] [] [] t95843 = true := by
  decide +kernel
def t95842 : CertTree := (.conflictDup 4 7 7 9)
theorem t95842_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,6,10,8,0,2] [] [] t95842 = true := by
  decide +kernel
def t95841 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t95841_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,6,0,8,0,2] [] [] t95841 = true := by
  decide +kernel
def t95840 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95840_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,6,0,8,0,2] [10] [] t95840 = true := by
  decide +kernel
def t95839 : CertTree := (.conflictDup 4 6 9 11)
theorem t95839_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,6,0,9,10,2] [] [] t95839 = true := by
  decide +kernel
def t95838 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t95838_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,6,10,9,0,2] [] [] t95838 = true := by
  decide +kernel
def t95837 : CertTree := (.conflictDup 2 4 4 7)
theorem t95837_ok : checkTreeNode 12 85 11 [1,3,10,8,7,5,6,0,9,0,2] [] [] t95837 = true := by
  decide +kernel
def t95836 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95836_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,6,0,9,0,2] [10] [] t95836 = true := by
  decide +kernel
def t95835 : CertTree := (.advance 5 7 t134107)
theorem t95835_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,0,9,8,2] [] [] t95835 = true := by
  dsimp only [t95835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134107_ok]
  decide +kernel
def t95834 : CertTree := (.advance 5 7 t134106)
theorem t95834_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,9,0,8,2] [] [] t95834 = true := by
  dsimp only [t95834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134106_ok]
  decide +kernel
def t95833 : CertTree := (.advance 5 7 t134105)
theorem t95833_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,6,0,0,8,2] [] [] t95833 = true := by
  dsimp only [t95833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134105_ok]
  decide +kernel
def t95832 : CertTree := (.conflictDup 5 8 8 11)
theorem t95832_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,9,8,10,2] [] [] t95832 = true := by
  decide +kernel
def t95831 : CertTree := (.conflictDup 3 5 7 9)
theorem t95831_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,6,9,8,0,2] [] [] t95831 = true := by
  decide +kernel
def t95830 : CertTree := (.conflictDup 2 4 7 9)
theorem t95830_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,6,9,8,0,2] [] [] t95830 = true := by
  decide +kernel
def t95829 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95829_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,9,8,0,2] [10] [] t95829 = true := by
  decide +kernel
def t95828 : CertTree := (.conflictDup 4 7 8 11)
theorem t95828_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,6,0,8,10,2] [] [] t95828 = true := by
  decide +kernel
def t95827 : CertTree := (.conflictDup 3 5 6 8)
theorem t95827_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,6,10,8,0,2] [] [] t95827 = true := by
  decide +kernel
def t95826 : CertTree := (.conflictDup 1 4 4 7)
theorem t95826_ok : checkTreeNode 12 85 11 [1,3,10,7,9,5,6,0,8,0,2] [] [] t95826 = true := by
  decide +kernel
def t95825 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95825_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,6,0,8,0,2] [10] [] t95825 = true := by
  decide +kernel
def t95824 : CertTree := (.conflictDup 5 8 8 10)
theorem t95824_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,8,9,10,2] [] [] t95824 = true := by
  decide +kernel
def t95823 : CertTree := (.conflictDup 3 5 7 9)
theorem t95823_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,6,8,9,0,2] [] [] t95823 = true := by
  decide +kernel
def t95822 : CertTree := (.conflictDup 2 4 7 9)
theorem t95822_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,6,8,9,0,2] [] [] t95822 = true := by
  decide +kernel
def t95821 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95821_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,6,8,9,0,2] [10] [] t95821 = true := by
  decide +kernel
def t95820 : CertTree := (.conflictDup 4 7 8 10)
theorem t95820_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,6,0,9,10,2] [] [] t95820 = true := by
  decide +kernel
def t95819 : CertTree := (.conflictDup 4 7 7 9)
theorem t95819_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,6,10,9,0,2] [] [] t95819 = true := by
  decide +kernel
def t95818 : CertTree := (.conflictDup 1 3 4 6)
theorem t95818_ok : checkTreeNode 12 85 11 [1,3,10,7,8,5,6,0,9,0,2] [] [] t95818 = true := by
  decide +kernel
def t95817 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95817_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,6,0,9,0,2] [10] [] t95817 = true := by
  decide +kernel
def t58570 : CertTree := (.branch false t95874 [(2,t95875),(3,t95876),(4,t95877),(7,t95878)])
theorem t58570_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,0,8,7,2] [] [] t58570 = true := by
  dsimp only [t58570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95874_ok,t95875_ok,t95876_ok,t95877_ok,t95878_ok]
  decide +kernel
def t58569 : CertTree := (.branch false t95869 [(2,t95870),(3,t95871),(4,t95872),(8,t95873)])
theorem t58569_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,8,0,7,2] [] [] t58569 = true := by
  dsimp only [t58569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95869_ok,t95870_ok,t95871_ok,t95872_ok,t95873_ok]
  decide +kernel
def t58568 : CertTree := (.branch false t95864 [(2,t95865),(3,t95866),(7,t95867),(8,t95868)])
theorem t58568_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,6,0,0,7,2] [] [] t58568 = true := by
  dsimp only [t58568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95864_ok,t95865_ok,t95866_ok,t95867_ok,t95868_ok]
  decide +kernel
def t58567 : CertTree := (.branch false t95859 [(2,t95860),(4,t95861),(7,t95862),(8,t95863)])
theorem t58567_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,0,0,7,2] [] [] t58567 = true := by
  dsimp only [t58567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95859_ok,t95860_ok,t95861_ok,t95862_ok,t95863_ok]
  decide +kernel
def t58566 : CertTree := (.conflictDup 6 8 8 10)
theorem t58566_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,9,7,8,2] [] [] t58566 = true := by
  decide +kernel
def t58565 : CertTree := (.advance 9 11 t95858)
theorem t58565_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,6,0,7,8,2] [] [] t58565 = true := by
  dsimp only [t58565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95858_ok]
  decide +kernel
def t58564 : CertTree := (.advance 9 11 t95857)
theorem t58564_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,6,0,7,8,2] [] [] t58564 = true := by
  dsimp only [t58564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95857_ok]
  decide +kernel
def t58563 : CertTree := (.dual 10000 [(3333,p 0x84206922106),(3334,p 0x2108162108)] [])
theorem t58563_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,6,0,7,8,2] [] [] t58563 = true := by
  decide +kernel
def t58562 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t58562_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,0,7,8,2] [9] [] t58562 = true := by
  decide +kernel
def t58561 : CertTree := (.conflictDup 5 7 9 11)
theorem t58561_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,6,0,7,9,2] [] [] t58561 = true := by
  decide +kernel
def t58560 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58560_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,6,9,7,0,2] [] [] t58560 = true := by
  decide +kernel
def t58559 : CertTree := (.branch false t95853 [(2,t95854),(7,t95855),(9,t95856)])
theorem t58559_ok : checkTreeNode 12 85 10 [1,3,0,9,8,5,6,0,7,0,2] [] [] t58559 = true := by
  dsimp only [t58559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95853_ok,t95854_ok,t95855_ok,t95856_ok]
  decide +kernel
def t58558 : CertTree := (.conflictDup 0 3 4 6)
theorem t58558_ok : checkTreeNode 12 85 10 [1,3,9,0,8,5,6,0,7,0,2] [] [] t58558 = true := by
  decide +kernel
def t58557 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58557_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,6,0,7,0,2] [9] [] t58557 = true := by
  decide +kernel
def t58556 : CertTree := (.conflictDup 5 7 9 11)
theorem t58556_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,0,7,9,2] [] [] t58556 = true := by
  decide +kernel
def t58555 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58555_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,9,7,0,2] [] [] t58555 = true := by
  decide +kernel
def t58554 : CertTree := (.branch false t95849 [(2,t95850),(7,t95851),(9,t95852)])
theorem t58554_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,6,0,7,0,2] [] [] t58554 = true := by
  dsimp only [t58554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95849_ok,t95850_ok,t95851_ok,t95852_ok]
  decide +kernel
def t58553 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t58553_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,6,0,7,0,2] [] [] t58553 = true := by
  decide +kernel
def t58552 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58552_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,0,7,0,2] [9] [] t58552 = true := by
  decide +kernel
def t58551 : CertTree := (.dual 10002 [(909,p 0x44d2c518820c2),(455,p 0x44d24418820c2)] [])
theorem t58551_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,7,9,8,2] [] [] t58551 = true := by
  decide +kernel
def t58550 : CertTree := (.advance 9 11 t95848)
theorem t58550_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,6,7,0,8,2] [] [] t58550 = true := by
  dsimp only [t58550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95848_ok]
  decide +kernel
def t58549 : CertTree := (.advance 9 11 t95847)
theorem t58549_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,6,7,0,8,2] [] [] t58549 = true := by
  dsimp only [t58549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95847_ok]
  decide +kernel
def t58548 : CertTree := (.conflictDup 0 3 6 8)
theorem t58548_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,6,7,0,8,2] [] [] t58548 = true := by
  decide +kernel
def t58547 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t58547_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,6,7,0,8,2] [9] [] t58547 = true := by
  decide +kernel
def t58546 : CertTree := (.conflictDup 5 7 9 11)
theorem t58546_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,7,0,9,2] [] [] t58546 = true := by
  decide +kernel
def t58545 : CertTree := (.dual 10002 [(357,p 0xb96a48b5205a8e2d4626414834518828c2),(1072,p 0x2e5a922d481e314824418820c2)] [])
theorem t58545_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,7,9,0,2] [] [] t58545 = true := by
  decide +kernel
def t58544 : CertTree := (.dual 13 [(1,p 0x5d72d2816938b4984a4a3c618830c2)] [])
theorem t58544_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,6,7,0,0,2] [] [] t58544 = true := by
  decide +kernel
def t58543 : CertTree := (.conflictDup 0 3 6 8)
theorem t58543_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,6,7,0,0,2] [] [] t58543 = true := by
  decide +kernel
def t58542 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58542_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,6,7,0,0,2] [9] [] t58542 = true := by
  decide +kernel
def t58541 : CertTree := (.advance 9 11 t95846)
theorem t58541_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,0,9,8,2] [] [] t58541 = true := by
  dsimp only [t58541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95846_ok]
  decide +kernel
def t58540 : CertTree := (.advance 9 11 t95845)
theorem t58540_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,9,0,8,2] [] [] t58540 = true := by
  dsimp only [t58540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95845_ok]
  decide +kernel
def t58539 : CertTree := (.advance 9 11 t95844)
theorem t58539_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,6,0,0,8,2] [] [] t58539 = true := by
  dsimp only [t58539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95844_ok]
  decide +kernel
def t58538 : CertTree := (.conflictDup 1 3 4 6)
theorem t58538_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,6,0,0,8,2] [] [] t58538 = true := by
  decide +kernel
def t58537 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t58537_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,0,0,8,2] [9] [] t58537 = true := by
  decide +kernel
def t58536 : CertTree := (.conflictDup 5 7 9 11)
theorem t58536_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,0,8,9,2] [] [] t58536 = true := by
  decide +kernel
def t58535 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58535_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,9,8,0,2] [] [] t58535 = true := by
  decide +kernel
def t58534 : CertTree := (.branch false t95840 [(2,t95841),(7,t95842),(9,t95843)])
theorem t58534_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,6,0,8,0,2] [] [] t58534 = true := by
  dsimp only [t58534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95840_ok,t95841_ok,t95842_ok,t95843_ok]
  decide +kernel
def t58533 : CertTree := (.conflictDup 1 3 4 6)
theorem t58533_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,6,0,8,0,2] [] [] t58533 = true := by
  decide +kernel
def t58532 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58532_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,0,8,0,2] [9] [] t58532 = true := by
  decide +kernel
def t58531 : CertTree := (.conflictDup 5 7 9 11)
theorem t58531_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,8,0,9,2] [] [] t58531 = true := by
  decide +kernel
def t58530 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58530_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,8,9,0,2] [] [] t58530 = true := by
  decide +kernel
def t58529 : CertTree := (.dual 10005 [(667,p 0xbae5a502d271693094944a483c718838c2),(666,p 0x2e4a52)] [])
theorem t58529_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,6,8,0,0,2] [] [] t58529 = true := by
  decide +kernel
def t58528 : CertTree := (.conflictDup 1 3 4 6)
theorem t58528_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,6,8,0,0,2] [] [] t58528 = true := by
  decide +kernel
def t58527 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t58527_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,6,8,0,0,2] [9] [] t58527 = true := by
  decide +kernel
def t58526 : CertTree := (.conflictDup 5 7 9 11)
theorem t58526_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,6,0,0,9,2] [] [] t58526 = true := by
  decide +kernel
def t58525 : CertTree := (.branch false t95836 [(2,t95837),(7,t95838),(9,t95839)])
theorem t58525_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,6,0,9,0,2] [] [] t58525 = true := by
  dsimp only [t58525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95836_ok,t95837_ok,t95838_ok,t95839_ok]
  decide +kernel
def t58524 : CertTree := (.conflictDup 3 5 6 8)
theorem t58524_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,6,9,0,0,2] [] [] t58524 = true := by
  decide +kernel
def t58523 : CertTree := (.conflictDup 1 3 4 6)
theorem t58523_ok : checkTreeNode 12 85 10 [1,3,9,8,7,5,6,0,0,0,2] [] [] t58523 = true := by
  decide +kernel
def t58522 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58522_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,6,0,0,0,2] [9] [] t58522 = true := by
  decide +kernel
def t58521 : CertTree := (.advance 9 11 t95835)
theorem t58521_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,0,9,8,2] [] [] t58521 = true := by
  dsimp only [t58521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95835_ok]
  decide +kernel
def t58520 : CertTree := (.advance 9 11 t95834)
theorem t58520_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,9,0,8,2] [] [] t58520 = true := by
  dsimp only [t58520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95834_ok]
  decide +kernel
def t58519 : CertTree := (.advance 9 11 t95833)
theorem t58519_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,6,0,0,8,2] [] [] t58519 = true := by
  dsimp only [t58519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95833_ok]
  decide +kernel
def t58518 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t58518_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,6,0,0,8,2] [] [] t58518 = true := by
  decide +kernel
def t58517 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t58517_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,0,0,8,2] [9] [] t58517 = true := by
  decide +kernel
def t58516 : CertTree := (.conflictDup 5 7 9 11)
theorem t58516_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,0,8,9,2] [] [] t58516 = true := by
  decide +kernel
def t58515 : CertTree := (.branch false t95829 [(2,t95830),(4,t95831),(9,t95832)])
theorem t58515_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,9,8,0,2] [] [] t58515 = true := by
  dsimp only [t58515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95829_ok,t95830_ok,t95831_ok,t95832_ok]
  decide +kernel
def t58514 : CertTree := (.branch false t95825 [(2,t95826),(7,t95827),(9,t95828)])
theorem t58514_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,6,0,8,0,2] [] [] t58514 = true := by
  dsimp only [t58514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95825_ok,t95826_ok,t95827_ok,t95828_ok]
  decide +kernel
def t58513 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t58513_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,6,0,8,0,2] [] [] t58513 = true := by
  decide +kernel
def t58512 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58512_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,0,8,0,2] [9] [] t58512 = true := by
  decide +kernel
def t58511 : CertTree := (.conflictDup 5 7 9 11)
theorem t58511_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,8,0,9,2] [] [] t58511 = true := by
  decide +kernel
def t58510 : CertTree := (.branch false t95821 [(2,t95822),(4,t95823),(9,t95824)])
theorem t58510_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,8,9,0,2] [] [] t58510 = true := by
  dsimp only [t58510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95821_ok,t95822_ok,t95823_ok,t95824_ok]
  decide +kernel
def t58509 : CertTree := (.conflictDup 4 6 6 8)
theorem t58509_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,6,8,0,0,2] [] [] t58509 = true := by
  decide +kernel
def t58508 : CertTree := (.conflictDup 1 4 5 8)
theorem t58508_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,6,8,0,0,2] [] [] t58508 = true := by
  decide +kernel
def t58507 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58507_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,6,8,0,0,2] [9] [] t58507 = true := by
  decide +kernel
def t58506 : CertTree := (.conflictDup 5 7 9 11)
theorem t58506_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,6,0,0,9,2] [] [] t58506 = true := by
  decide +kernel
def t58505 : CertTree := (.branch false t95817 [(2,t95818),(7,t95819),(9,t95820)])
theorem t58505_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,6,0,9,0,2] [] [] t58505 = true := by
  dsimp only [t58505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95817_ok,t95818_ok,t95819_ok,t95820_ok]
  decide +kernel
def t58504 : CertTree := (.conflictDup 3 5 6 8)
theorem t58504_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,6,9,0,0,2] [] [] t58504 = true := by
  decide +kernel
def t58503 : CertTree := (.conflictDup 1 4 4 7)
theorem t58503_ok : checkTreeNode 12 85 10 [1,3,9,7,8,5,6,0,0,0,2] [] [] t58503 = true := by
  decide +kernel
def t58502 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58502_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,6,0,0,0,2] [9] [] t58502 = true := by
  decide +kernel
def t31094 : CertTree := (.advance 9 11 t58570)
theorem t31094_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,8,7,2] [] [] t31094 = true := by
  dsimp only [t31094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58570_ok]
  decide +kernel
def t31093 : CertTree := (.advance 9 11 t58569)
theorem t31093_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,8,0,7,2] [] [] t31093 = true := by
  dsimp only [t31093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58569_ok]
  decide +kernel
def t31092 : CertTree := (.advance 9 11 t58568)
theorem t31092_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,6,0,0,7,2] [] [] t31092 = true := by
  dsimp only [t31092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58568_ok]
  decide +kernel
def t31091 : CertTree := (.advance 9 11 t58567)
theorem t31091_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,6,0,0,7,2] [] [] t31091 = true := by
  dsimp only [t31091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58567_ok]
  decide +kernel
def t31090 : CertTree := (.conflictDup 1 3 5 7)
theorem t31090_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,6,0,0,7,2] [] [] t31090 = true := by
  decide +kernel
def t31089 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t31089_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,0,7,2] [8] [] t31089 = true := by
  decide +kernel
def t31088 : CertTree := (.branch false t58562 [(2,t58563),(3,t58564),(4,t58565),(7,t58566)])
theorem t31088_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,7,8,2] [] [] t31088 = true := by
  dsimp only [t31088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58562_ok,t58563_ok,t58564_ok,t58565_ok,t58566_ok]
  decide +kernel
def t31087 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31087_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,8,7,0,2] [] [] t31087 = true := by
  decide +kernel
def t31086 : CertTree := (.branch false t58557 [(2,t58558),(3,t58559),(7,t58560),(9,t58561)])
theorem t31086_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,6,0,7,0,2] [] [] t31086 = true := by
  dsimp only [t31086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58557_ok,t58558_ok,t58559_ok,t58560_ok,t58561_ok]
  decide +kernel
def t31085 : CertTree := (.branch false t58552 [(2,t58553),(4,t58554),(7,t58555),(9,t58556)])
theorem t31085_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,6,0,7,0,2] [] [] t31085 = true := by
  dsimp only [t31085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58552_ok,t58553_ok,t58554_ok,t58555_ok,t58556_ok]
  decide +kernel
def t31084 : CertTree := (.conflictDup 1 3 5 7)
theorem t31084_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,6,0,7,0,2] [] [] t31084 = true := by
  decide +kernel
def t31083 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31083_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,0,7,0,2] [8] [] t31083 = true := by
  decide +kernel
def t31082 : CertTree := (.branch false t58547 [(2,t58548),(3,t58549),(4,t58550),(8,t58551)])
theorem t31082_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,7,0,8,2] [] [] t31082 = true := by
  dsimp only [t31082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58547_ok,t58548_ok,t58549_ok,t58550_ok,t58551_ok]
  decide +kernel
def t31081 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31081_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,7,8,0,2] [] [] t31081 = true := by
  decide +kernel
def t31080 : CertTree := (.conflictDup 4 6 6 8)
theorem t31080_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,6,7,0,0,2] [] [] t31080 = true := by
  decide +kernel
def t31079 : CertTree := (.branch false t58542 [(2,t58543),(4,t58544),(8,t58545),(9,t58546)])
theorem t31079_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,6,7,0,0,2] [] [] t31079 = true := by
  dsimp only [t31079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58542_ok,t58543_ok,t58544_ok,t58545_ok,t58546_ok]
  decide +kernel
def t31078 : CertTree := (.conflictDup 1 3 5 7)
theorem t31078_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,6,7,0,0,2] [] [] t31078 = true := by
  decide +kernel
def t31077 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t31077_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,6,7,0,0,2] [8] [] t31077 = true := by
  decide +kernel
def t31076 : CertTree := (.branch false t58537 [(2,t58538),(3,t58539),(7,t58540),(8,t58541)])
theorem t31076_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,6,0,0,8,2] [] [] t31076 = true := by
  dsimp only [t31076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58537_ok,t58538_ok,t58539_ok,t58540_ok,t58541_ok]
  decide +kernel
def t31075 : CertTree := (.branch false t58532 [(2,t58533),(3,t58534),(7,t58535),(9,t58536)])
theorem t31075_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,6,0,8,0,2] [] [] t31075 = true := by
  dsimp only [t31075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58532_ok,t58533_ok,t58534_ok,t58535_ok,t58536_ok]
  decide +kernel
def t31074 : CertTree := (.branch false t58527 [(2,t58528),(3,t58529),(8,t58530),(9,t58531)])
theorem t31074_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,6,8,0,0,2] [] [] t31074 = true := by
  dsimp only [t31074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58527_ok,t58528_ok,t58529_ok,t58530_ok,t58531_ok]
  decide +kernel
def t31073 : CertTree := (.branch false t58522 [(2,t58523),(7,t58524),(8,t58525),(9,t58526)])
theorem t31073_ok : checkTreeNode 12 85 9 [1,3,0,8,7,5,6,0,0,0,2] [] [] t31073 = true := by
  dsimp only [t31073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58522_ok,t58523_ok,t58524_ok,t58525_ok,t58526_ok]
  decide +kernel
def t31072 : CertTree := (.conflictDup 1 3 5 7)
theorem t31072_ok : checkTreeNode 12 85 9 [1,3,8,0,7,5,6,0,0,0,2] [] [] t31072 = true := by
  decide +kernel
def t31071 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t31071_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,6,0,0,0,2] [8] [] t31071 = true := by
  decide +kernel
def t31070 : CertTree := (.branch false t58517 [(2,t58518),(4,t58519),(7,t58520),(8,t58521)])
theorem t31070_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,6,0,0,8,2] [] [] t31070 = true := by
  dsimp only [t31070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58517_ok,t58518_ok,t58519_ok,t58520_ok,t58521_ok]
  decide +kernel
def t31069 : CertTree := (.branch false t58512 [(2,t58513),(4,t58514),(7,t58515),(9,t58516)])
theorem t31069_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,6,0,8,0,2] [] [] t31069 = true := by
  dsimp only [t31069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58512_ok,t58513_ok,t58514_ok,t58515_ok,t58516_ok]
  decide +kernel
def t31068 : CertTree := (.branch false t58507 [(2,t58508),(4,t58509),(8,t58510),(9,t58511)])
theorem t31068_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,6,8,0,0,2] [] [] t31068 = true := by
  dsimp only [t31068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58507_ok,t58508_ok,t58509_ok,t58510_ok,t58511_ok]
  decide +kernel
def t31067 : CertTree := (.branch false t58502 [(2,t58503),(7,t58504),(8,t58505),(9,t58506)])
theorem t31067_ok : checkTreeNode 12 85 9 [1,3,0,7,8,5,6,0,0,0,2] [] [] t31067 = true := by
  dsimp only [t31067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58502_ok,t58503_ok,t58504_ok,t58505_ok,t58506_ok]
  decide +kernel
def t31066 : CertTree := (.conflictDup 1 3 5 7)
theorem t31066_ok : checkTreeNode 12 85 9 [1,3,8,7,0,5,6,0,0,0,2] [] [] t31066 = true := by
  decide +kernel
def t31065 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t31065_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,6,0,0,0,2] [8] [] t31065 = true := by
  decide +kernel
def t15553 : CertTree := (.branch false t31089 [(2,t31090),(3,t31091),(4,t31092),(7,t31093),(8,t31094)])
theorem t15553_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,0,7,2] [] [] t15553 = true := by
  dsimp only [t15553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31089_ok,t31090_ok,t31091_ok,t31092_ok,t31093_ok,t31094_ok]
  decide +kernel
def t15552 : CertTree := (.branch false t31083 [(2,t31084),(3,t31085),(4,t31086),(7,t31087),(9,t31088)])
theorem t15552_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,7,0,2] [] [] t15552 = true := by
  dsimp only [t15552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31083_ok,t31084_ok,t31085_ok,t31086_ok,t31087_ok,t31088_ok]
  decide +kernel
def t15551 : CertTree := (.branch false t31077 [(2,t31078),(3,t31079),(4,t31080),(8,t31081),(9,t31082)])
theorem t15551_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,7,0,0,2] [] [] t15551 = true := by
  dsimp only [t15551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31077_ok,t31078_ok,t31079_ok,t31080_ok,t31081_ok,t31082_ok]
  decide +kernel
def t15550 : CertTree := (.branch false t31071 [(2,t31072),(3,t31073),(7,t31074),(8,t31075),(9,t31076)])
theorem t15550_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,6,0,0,0,2] [] [] t15550 = true := by
  dsimp only [t15550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31071_ok,t31072_ok,t31073_ok,t31074_ok,t31075_ok,t31076_ok]
  decide +kernel
def t15549 : CertTree := (.branch false t31065 [(2,t31066),(4,t31067),(7,t31068),(8,t31069),(9,t31070)])
theorem t15549_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,6,0,0,0,2] [] [] t15549 = true := by
  dsimp only [t15549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31065_ok,t31066_ok,t31067_ok,t31068_ok,t31069_ok,t31070_ok]
  decide +kernel
def t15548 : CertTree := (.conflictDup 0 3 5 7)
theorem t15548_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,6,0,0,0,2] [] [] t15548 = true := by
  decide +kernel
def t15547 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t15547_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,6,0,0,0,2] [7] [] t15547 = true := by
  decide +kernel
def t7221 : CertTree := (.branch false t15547 [(2,t15548),(3,t15549),(4,t15550),(7,t15551),(8,t15552),(9,t15553)])
theorem t7221_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,6,0,0,0,2] [] [] t7221 = true := by
  dsimp only [t7221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15547_ok,t15548_ok,t15549_ok,t15550_ok,t15551_ok,t15552_ok,t15553_ok]
  decide +kernel
end Pure12L85
