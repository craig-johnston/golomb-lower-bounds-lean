import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203069 : CertTree := (.conflictDup 3 6 6 8)
theorem t203069_ok : checkTreeNode 12 85 15 [1,5,0,8,13,4,11,14,2,7,3] [] [] t203069 = true := by
  decide +kernel
def t203068 : CertTree := (.conflictDup 0 4 4 7)
theorem t203068_ok : checkTreeNode 12 85 15 [1,5,14,8,13,4,11,0,2,7,3] [] [] t203068 = true := by
  decide +kernel
def t203067 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203067_ok : checkTreeNode 12 85 15 [1,5,0,8,13,4,11,0,2,7,3] [14] [] t203067 = true := by
  decide +kernel
def t190076 : CertTree := (.conflictDup 5 7 7 9)
theorem t190076_ok : checkTreeNode 12 85 14 [1,5,0,8,0,4,11,13,2,7,3] [] [] t190076 = true := by
  decide +kernel
def t190075 : CertTree := (.branch false t203067 [(2,t203068),(7,t203069)])
theorem t190075_ok : checkTreeNode 12 85 14 [1,5,0,8,13,4,11,0,2,7,3] [] [] t190075 = true := by
  dsimp only [t190075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203067_ok,t203068_ok,t203069_ok]
  decide +kernel
def t190074 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t190074_ok : checkTreeNode 12 85 14 [1,5,13,8,0,4,11,0,2,7,3] [] [] t190074 = true := by
  decide +kernel
def t190073 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190073_ok : checkTreeNode 12 85 14 [1,5,0,8,0,4,11,0,2,7,3] [13] [] t190073 = true := by
  decide +kernel
def t190072 : CertTree := (.conflictDup 5 7 8 11)
theorem t190072_ok : checkTreeNode 12 85 14 [1,5,0,9,7,4,13,8,2,12,3] [] [] t190072 = true := by
  decide +kernel
def t190071 : CertTree := (.conflictDup 2 4 7 10)
theorem t190071_ok : checkTreeNode 12 85 14 [1,5,13,9,7,4,0,8,2,12,3] [] [] t190071 = true := by
  decide +kernel
def t190070 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t190070_ok : checkTreeNode 12 85 14 [1,5,0,9,7,4,0,8,2,12,3] [13] [] t190070 = true := by
  decide +kernel
def t164106 : CertTree := (.branch false t190073 [(2,t190074),(4,t190075),(7,t190076)])
theorem t164106_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,11,0,2,7,3] [] [] t164106 = true := by
  dsimp only [t164106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190073_ok,t190074_ok,t190075_ok,t190076_ok]
  decide +kernel
def t164105 : CertTree := (.branch false t190070 [(2,t190071),(6,t190072)])
theorem t164105_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,0,8,2,12,3] [] [] t164105 = true := by
  dsimp only [t164105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190070_ok,t190071_ok,t190072_ok]
  decide +kernel
def t164104 : CertTree := (.conflictDup 3 6 6 8)
theorem t164104_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,12,8,2,0,3] [] [] t164104 = true := by
  decide +kernel
def t164103 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t164103_ok : checkTreeNode 12 85 13 [1,5,12,9,7,4,0,8,2,0,3] [] [] t164103 = true := by
  decide +kernel
def t164102 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t164102_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,0,8,2,0,3] [12] [] t164102 = true := by
  decide +kernel
def t126669 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126669_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,0,11,2,7,3] [] [] t126669 = true := by
  decide +kernel
def t126668 : CertTree := (.advance 8 11 t164106)
theorem t126668_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,11,0,2,7,3] [] [] t126668 = true := by
  dsimp only [t126668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164106_ok]
  decide +kernel
def t126667 : CertTree := (.dual 4 [(1,p 0x99e39cc1c318818c2),(1,p 0x133c739818c6)] [])
theorem t126667_ok : checkTreeNode 12 85 12 [1,5,0,8,11,4,0,0,2,7,3] [] [] t126667 = true := by
  decide +kernel
def t126666 : CertTree := (.dual 4 [(1,p 0x4cf1ce61a2948),(1,p 0x133c7398294a)] [])
theorem t126666_ok : checkTreeNode 12 85 12 [1,5,11,8,0,4,0,0,2,7,3] [] [] t126666 = true := by
  decide +kernel
def t126665 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t126665_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,0,0,2,7,3] [11] [] t126665 = true := by
  decide +kernel
def t126664 : CertTree := (.branch false t164102 [(2,t164103),(6,t164104),(9,t164105)])
theorem t126664_ok : checkTreeNode 12 85 12 [1,5,0,9,7,4,0,8,2,0,3] [] [] t126664 = true := by
  dsimp only [t126664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164102_ok,t164103_ok,t164104_ok,t164105_ok]
  decide +kernel
def t126663 : CertTree := (.conflictDup 3 5 8 11)
theorem t126663_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,0,8,2,11,3] [] [] t126663 = true := by
  decide +kernel
def t126662 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t126662_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,11,8,2,0,3] [] [] t126662 = true := by
  decide +kernel
def t126661 : CertTree := (.conflictDup 1 3 3 5)
theorem t126661_ok : checkTreeNode 12 85 12 [1,5,11,7,9,4,0,8,2,0,3] [] [] t126661 = true := by
  decide +kernel
def t126660 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t126660_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,0,8,2,0,3] [11] [] t126660 = true := by
  decide +kernel
def t89847 : CertTree := (.branch false t126665 [(2,t126666),(4,t126667),(6,t126668),(7,t126669)])
theorem t89847_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,0,0,2,7,3] [] [] t89847 = true := by
  dsimp only [t89847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126665_ok,t126666_ok,t126667_ok,t126668_ok,t126669_ok]
  decide +kernel
def t89846 : CertTree := (.conflictDup 4 6 8 10)
theorem t89846_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,0,2,10,3] [] [] t89846 = true := by
  decide +kernel
def t89845 : CertTree := (.conflictDup 4 6 7 9)
theorem t89845_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,10,2,0,3] [] [] t89845 = true := by
  decide +kernel
def t89844 : CertTree := (.conflictDup 2 4 4 7)
theorem t89844_ok : checkTreeNode 12 85 11 [1,5,10,9,8,4,7,0,2,0,3] [] [] t89844 = true := by
  decide +kernel
def t89843 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89843_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,0,2,0,3] [10] [] t89843 = true := by
  decide +kernel
def t89842 : CertTree := (.conflictDup 0 3 8 11)
theorem t89842_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,0,2,10,3] [] [] t89842 = true := by
  decide +kernel
def t89841 : CertTree := (.conflictDup 4 6 7 9)
theorem t89841_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,10,2,0,3] [] [] t89841 = true := by
  decide +kernel
def t89840 : CertTree := (.conflictDup 2 4 4 7)
theorem t89840_ok : checkTreeNode 12 85 11 [1,5,9,10,8,4,7,0,2,0,3] [] [] t89840 = true := by
  decide +kernel
def t89839 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89839_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,0,2,0,3] [10] [] t89839 = true := by
  decide +kernel
def t89838 : CertTree := (.conflictDup 4 6 9 11)
theorem t89838_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,0,2,10,3] [] [] t89838 = true := by
  decide +kernel
def t89837 : CertTree := (.conflictDup 3 5 6 8)
theorem t89837_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,10,2,0,3] [] [] t89837 = true := by
  decide +kernel
def t89836 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t89836_ok : checkTreeNode 12 85 11 [1,5,10,8,9,4,7,0,2,0,3] [] [] t89836 = true := by
  decide +kernel
def t89835 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89835_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,0,2,0,3] [10] [] t89835 = true := by
  decide +kernel
def t89834 : CertTree := (.advance 4 6 t126664)
theorem t89834_ok : checkTreeNode 12 85 11 [1,5,0,9,7,4,0,8,2,0,3] [] [] t89834 = true := by
  dsimp only [t89834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126664_ok]
  decide +kernel
def t89833 : CertTree := (.branch false t126660 [(2,t126661),(6,t126662),(9,t126663)])
theorem t89833_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,8,2,0,3] [] [] t89833 = true := by
  dsimp only [t89833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126660_ok,t126661_ok,t126662_ok,t126663_ok]
  decide +kernel
def t89832 : CertTree := (.conflictDup 4 6 9 11)
theorem t89832_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,0,2,10,3] [] [] t89832 = true := by
  decide +kernel
def t89831 : CertTree := (.conflictDup 5 7 7 9)
theorem t89831_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,10,2,0,3] [] [] t89831 = true := by
  decide +kernel
def t89830 : CertTree := (.conflictDup 0 3 3 5)
theorem t89830_ok : checkTreeNode 12 85 11 [1,5,10,7,9,4,8,0,2,0,3] [] [] t89830 = true := by
  decide +kernel
def t89829 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89829_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,0,2,0,3] [10] [] t89829 = true := by
  decide +kernel
def t89828 : CertTree := (.conflictDup 3 5 8 11)
theorem t89828_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,9,2,10,3] [] [] t89828 = true := by
  decide +kernel
def t89827 : CertTree := (.conflictDup 3 6 6 8)
theorem t89827_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,10,9,2,0,3] [] [] t89827 = true := by
  decide +kernel
def t89826 : CertTree := (.conflictDup 1 3 3 5)
theorem t89826_ok : checkTreeNode 12 85 11 [1,5,10,7,8,4,0,9,2,0,3] [] [] t89826 = true := by
  decide +kernel
def t89825 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89825_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,9,2,0,3] [10] [] t89825 = true := by
  decide +kernel
def t89824 : CertTree := (.conflictDup 5 7 9 11)
theorem t89824_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,0,2,10,3] [] [] t89824 = true := by
  decide +kernel
def t89823 : CertTree := (.conflictDup 4 6 7 9)
theorem t89823_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,10,2,0,3] [] [] t89823 = true := by
  decide +kernel
def t89822 : CertTree := (.conflictDup 1 3 3 5)
theorem t89822_ok : checkTreeNode 12 85 11 [1,5,10,7,8,4,9,0,2,0,3] [] [] t89822 = true := by
  decide +kernel
def t89821 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89821_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,0,2,0,3] [10] [] t89821 = true := by
  decide +kernel
def t54115 : CertTree := (.advance 9 11 t89847)
theorem t54115_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,0,2,7,3] [] [] t54115 = true := by
  dsimp only [t54115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89847_ok]
  decide +kernel
def t54114 : CertTree := (.conflictDup 4 6 9 11)
theorem t54114_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,0,2,9,3] [] [] t54114 = true := by
  decide +kernel
def t54113 : CertTree := (.conflictDup 5 7 7 9)
theorem t54113_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,9,2,0,3] [] [] t54113 = true := by
  decide +kernel
def t54112 : CertTree := (.branch false t89843 [(2,t89844),(7,t89845),(9,t89846)])
theorem t54112_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,7,0,2,0,3] [] [] t54112 = true := by
  dsimp only [t54112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89843_ok,t89844_ok,t89845_ok,t89846_ok]
  decide +kernel
def t54111 : CertTree := (.branch false t89839 [(3,t89840),(7,t89841),(9,t89842)])
theorem t54111_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,7,0,2,0,3] [] [] t54111 = true := by
  dsimp only [t54111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89839_ok,t89840_ok,t89841_ok,t89842_ok]
  decide +kernel
def t54110 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54110_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,0,2,0,3] [9] [] t54110 = true := by
  decide +kernel
def t54109 : CertTree := (.conflictDup 5 7 8 10)
theorem t54109_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,0,2,9,3] [] [] t54109 = true := by
  decide +kernel
def t54108 : CertTree := (.conflictDup 5 7 7 9)
theorem t54108_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,9,2,0,3] [] [] t54108 = true := by
  decide +kernel
def t54107 : CertTree := (.branch false t89835 [(2,t89836),(7,t89837),(9,t89838)])
theorem t54107_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,7,0,2,0,3] [] [] t54107 = true := by
  dsimp only [t54107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89835_ok,t89836_ok,t89837_ok,t89838_ok]
  decide +kernel
def t54106 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54106_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,7,0,2,0,3] [] [] t54106 = true := by
  decide +kernel
def t54105 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54105_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,0,2,0,3] [9] [] t54105 = true := by
  decide +kernel
def t54104 : CertTree := (.conflictDup 0 3 8 11)
theorem t54104_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,0,2,9,3] [] [] t54104 = true := by
  decide +kernel
def t54103 : CertTree := (.conflictDup 5 7 7 9)
theorem t54103_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,9,2,0,3] [] [] t54103 = true := by
  decide +kernel
def t54102 : CertTree := (.conflictDup 1 3 4 6)
theorem t54102_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,7,0,2,0,3] [] [] t54102 = true := by
  decide +kernel
def t54101 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54101_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,7,0,2,0,3] [] [] t54101 = true := by
  decide +kernel
def t54100 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t54100_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,0,2,0,3] [9] [] t54100 = true := by
  decide +kernel
def t54099 : CertTree := (.conflictDup 4 6 8 10)
theorem t54099_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,8,2,9,3] [] [] t54099 = true := by
  decide +kernel
def t54098 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t54098_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,9,8,2,0,3] [] [] t54098 = true := by
  decide +kernel
def t54097 : CertTree := (.advance 7 9 t89834)
theorem t54097_ok : checkTreeNode 12 85 10 [1,5,0,9,7,4,0,8,2,0,3] [] [] t54097 = true := by
  dsimp only [t54097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89834_ok]
  decide +kernel
def t54096 : CertTree := (.dual 5001 [(682,p 0xb96a48b520992730739468a41842082102),(227,p 0xb96a48739c2108)] [])
theorem t54096_ok : checkTreeNode 12 85 10 [1,5,9,0,7,4,0,8,2,0,3] [] [] t54096 = true := by
  decide +kernel
def t54095 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t54095_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,8,2,0,3] [9] [] t54095 = true := by
  decide +kernel
def t54094 : CertTree := (.conflictDup 5 7 9 11)
theorem t54094_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,0,2,9,3] [] [] t54094 = true := by
  decide +kernel
def t54093 : CertTree := (.conflictDup 4 6 7 9)
theorem t54093_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,9,2,0,3] [] [] t54093 = true := by
  decide +kernel
def t54092 : CertTree := (.dual 10006 [(455,p 0xb96a4972d071683094144a083c618830c2),(1363,p 0x5cb5244a101c318818c2)] [])
theorem t54092_ok : checkTreeNode 12 85 10 [1,5,0,9,7,4,8,0,2,0,3] [] [] t54092 = true := by
  decide +kernel
def t54091 : CertTree := (.dual 10006 [(556,p 0xb96a4972d0714830941478e41862083102),(277,p 0x2e5a924c841c2908),(695,p 0xb96a4894202908),(278,p 0xb96a4894202108)] [])
theorem t54091_ok : checkTreeNode 12 85 10 [1,5,9,0,7,4,8,0,2,0,3] [] [] t54091 = true := by
  decide +kernel
def t54090 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54090_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,0,2,0,3] [9] [] t54090 = true := by
  decide +kernel
def t54089 : CertTree := (.conflictDup 4 6 8 10)
theorem t54089_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,0,2,9,3] [] [] t54089 = true := by
  decide +kernel
def t54088 : CertTree := (.conflictDup 4 6 7 9)
theorem t54088_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,9,2,0,3] [] [] t54088 = true := by
  decide +kernel
def t54087 : CertTree := (.dual 10006 [(455,p 0xb96a4972d071683094144a083c618830c2),(1363,p 0x5cb5244a101c318818c2)] [])
theorem t54087_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,9,0,2,0,3] [] [] t54087 = true := by
  decide +kernel
def t54086 : CertTree := (.conflictDup 0 3 3 5)
theorem t54086_ok : checkTreeNode 12 85 10 [1,5,9,8,7,4,0,0,2,0,3] [] [] t54086 = true := by
  decide +kernel
def t54085 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t54085_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,0,2,0,3] [9] [] t54085 = true := by
  decide +kernel
def t54084 : CertTree := (.conflictDup 0 3 8 11)
theorem t54084_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,0,2,9,3] [] [] t54084 = true := by
  decide +kernel
def t54083 : CertTree := (.conflictDup 4 6 7 9)
theorem t54083_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,9,2,0,3] [] [] t54083 = true := by
  decide +kernel
def t54082 : CertTree := (.conflictDup 1 3 5 7)
theorem t54082_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,9,0,2,0,3] [] [] t54082 = true := by
  decide +kernel
def t54081 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t54081_ok : checkTreeNode 12 85 10 [1,5,8,9,7,4,0,0,2,0,3] [] [] t54081 = true := by
  decide +kernel
def t54080 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t54080_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,0,2,0,3] [9] [] t54080 = true := by
  decide +kernel
def t54079 : CertTree := (.conflictDup 7 9 9 11)
theorem t54079_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,9,2,8,3] [] [] t54079 = true := by
  decide +kernel
def t54078 : CertTree := (.conflictDup 5 7 8 11)
theorem t54078_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,0,2,8,3] [] [] t54078 = true := by
  decide +kernel
def t54077 : CertTree := (.conflictDup 4 6 8 11)
theorem t54077_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,0,2,8,3] [] [] t54077 = true := by
  decide +kernel
def t54076 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t54076_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,0,2,8,3] [] [] t54076 = true := by
  decide +kernel
def t54075 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t54075_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,0,2,8,3] [9] [] t54075 = true := by
  decide +kernel
def t54074 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t54074_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,8,2,9,3] [] [] t54074 = true := by
  decide +kernel
def t54073 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54073_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,8,2,0,3] [] [] t54073 = true := by
  decide +kernel
def t54072 : CertTree := (.advance 7 9 t89833)
theorem t54072_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,8,2,0,3] [] [] t54072 = true := by
  dsimp only [t54072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89833_ok]
  decide +kernel
def t54071 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t54071_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,8,2,0,3] [] [] t54071 = true := by
  decide +kernel
def t54070 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t54070_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,8,2,0,3] [9] [] t54070 = true := by
  decide +kernel
def t54069 : CertTree := (.conflictDup 5 7 9 11)
theorem t54069_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,0,2,9,3] [] [] t54069 = true := by
  decide +kernel
def t54068 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54068_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,9,2,0,3] [] [] t54068 = true := by
  decide +kernel
def t54067 : CertTree := (.branch false t89829 [(2,t89830),(7,t89831),(9,t89832)])
theorem t54067_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,8,0,2,0,3] [] [] t54067 = true := by
  dsimp only [t54067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89829_ok,t89830_ok,t89831_ok,t89832_ok]
  decide +kernel
def t54066 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(833,p 0xb96a489420314a)] [])
theorem t54066_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,8,0,2,0,3] [] [] t54066 = true := by
  decide +kernel
def t54065 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54065_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,0,2,0,3] [9] [] t54065 = true := by
  decide +kernel
def t54064 : CertTree := (.conflictDup 4 6 9 11)
theorem t54064_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,0,2,9,3] [] [] t54064 = true := by
  decide +kernel
def t54063 : CertTree := (.branch false t89825 [(2,t89826),(6,t89827),(9,t89828)])
theorem t54063_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,9,2,0,3] [] [] t54063 = true := by
  dsimp only [t54063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89825_ok,t89826_ok,t89827_ok,t89828_ok]
  decide +kernel
def t54062 : CertTree := (.branch false t89821 [(2,t89822),(7,t89823),(9,t89824)])
theorem t54062_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,9,0,2,0,3] [] [] t54062 = true := by
  dsimp only [t54062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89821_ok,t89822_ok,t89823_ok,t89824_ok]
  decide +kernel
def t54061 : CertTree := (.conflictDup 0 3 3 5)
theorem t54061_ok : checkTreeNode 12 85 10 [1,5,9,7,8,4,0,0,2,0,3] [] [] t54061 = true := by
  decide +kernel
def t54060 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t54060_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,0,2,0,3] [9] [] t54060 = true := by
  decide +kernel
def t28833 : CertTree := (.conflictDup 1 3 9 11)
theorem t28833_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,0,2,8,3] [] [] t28833 = true := by
  decide +kernel
def t28832 : CertTree := (.dual 5001 [(682,p 0x172d4916a41324e61e68a41842082102),(227,p 0x2e5a921ce71a2108)] [])
theorem t28832_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,8,2,0,3] [] [] t28832 = true := by
  decide +kernel
def t28831 : CertTree := (.conflictDup 0 3 5 7)
theorem t28831_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,8,0,2,0,3] [] [] t28831 = true := by
  decide +kernel
def t28830 : CertTree := (.conflictDup 0 3 4 6)
theorem t28830_ok : checkTreeNode 12 85 9 [1,6,5,0,8,4,0,0,2,0,3] [] [] t28830 = true := by
  decide +kernel
def t28829 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28829_ok : checkTreeNode 12 85 9 [1,6,5,8,0,4,0,0,2,0,3] [] [] t28829 = true := by
  decide +kernel
def t28828 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28828_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,0,2,0,3] [8] [] t28828 = true := by
  decide +kernel
def t28827 : CertTree := (.conflictDup 7 9 9 11)
theorem t28827_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,8,2,7,3] [] [] t28827 = true := by
  decide +kernel
def t28826 : CertTree := (.conflictDup 5 7 8 11)
theorem t28826_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,0,2,7,3] [] [] t28826 = true := by
  decide +kernel
def t28825 : CertTree := (.conflictDup 4 6 8 11)
theorem t28825_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,0,2,7,3] [] [] t28825 = true := by
  decide +kernel
def t28824 : CertTree := (.advance 8 10 t54115)
theorem t28824_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,0,2,7,3] [] [] t28824 = true := by
  dsimp only [t28824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54115_ok]
  decide +kernel
def t28823 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t28823_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,0,2,7,3] [] [] t28823 = true := by
  decide +kernel
def t28822 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t28822_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,0,2,7,3] [8] [] t28822 = true := by
  decide +kernel
def t28821 : CertTree := (.conflictDup 5 7 9 11)
theorem t28821_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,0,2,8,3] [] [] t28821 = true := by
  decide +kernel
def t28820 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28820_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,8,2,0,3] [] [] t28820 = true := by
  decide +kernel
def t28819 : CertTree := (.branch false t54110 [(2,t54111),(3,t54112),(7,t54113),(9,t54114)])
theorem t28819_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,7,0,2,0,3] [] [] t28819 = true := by
  dsimp only [t28819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54110_ok,t54111_ok,t54112_ok,t54113_ok,t54114_ok]
  decide +kernel
def t28818 : CertTree := (.branch false t54105 [(2,t54106),(4,t54107),(7,t54108),(9,t54109)])
theorem t28818_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,7,0,2,0,3] [] [] t28818 = true := by
  dsimp only [t28818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54105_ok,t54106_ok,t54107_ok,t54108_ok,t54109_ok]
  decide +kernel
def t28817 : CertTree := (.branch false t54100 [(3,t54101),(4,t54102),(7,t54103),(9,t54104)])
theorem t28817_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,7,0,2,0,3] [] [] t28817 = true := by
  dsimp only [t28817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54100_ok,t54101_ok,t54102_ok,t54103_ok,t54104_ok]
  decide +kernel
def t28816 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28816_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,0,2,0,3] [8] [] t28816 = true := by
  decide +kernel
def t28815 : CertTree := (.conflictDup 4 6 9 11)
theorem t28815_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,0,2,8,3] [] [] t28815 = true := by
  decide +kernel
def t28814 : CertTree := (.branch false t54095 [(2,t54096),(3,t54097),(6,t54098),(9,t54099)])
theorem t28814_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,8,2,0,3] [] [] t28814 = true := by
  dsimp only [t28814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54095_ok,t54096_ok,t54097_ok,t54098_ok,t54099_ok]
  decide +kernel
def t28813 : CertTree := (.branch false t54090 [(2,t54091),(3,t54092),(7,t54093),(9,t54094)])
theorem t28813_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,8,0,2,0,3] [] [] t28813 = true := by
  dsimp only [t28813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54090_ok,t54091_ok,t54092_ok,t54093_ok,t54094_ok]
  decide +kernel
def t28812 : CertTree := (.branch false t54085 [(2,t54086),(6,t54087),(7,t54088),(9,t54089)])
theorem t28812_ok : checkTreeNode 12 85 9 [1,5,0,8,7,4,0,0,2,0,3] [] [] t28812 = true := by
  dsimp only [t28812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54085_ok,t54086_ok,t54087_ok,t54088_ok,t54089_ok]
  decide +kernel
def t28811 : CertTree := (.branch false t54080 [(3,t54081),(6,t54082),(7,t54083),(9,t54084)])
theorem t28811_ok : checkTreeNode 12 85 9 [1,5,8,0,7,4,0,0,2,0,3] [] [] t28811 = true := by
  dsimp only [t28811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54080_ok,t54081_ok,t54082_ok,t54083_ok,t54084_ok]
  decide +kernel
def t28810 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28810_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,0,2,0,3] [8] [] t28810 = true := by
  decide +kernel
def t28809 : CertTree := (.branch false t54075 [(2,t54076),(4,t54077),(6,t54078),(7,t54079)])
theorem t28809_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,0,2,8,3] [] [] t28809 = true := by
  dsimp only [t28809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54075_ok,t54076_ok,t54077_ok,t54078_ok,t54079_ok]
  decide +kernel
def t28808 : CertTree := (.branch false t54070 [(2,t54071),(4,t54072),(6,t54073),(9,t54074)])
theorem t28808_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,8,2,0,3] [] [] t28808 = true := by
  dsimp only [t28808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54070_ok,t54071_ok,t54072_ok,t54073_ok,t54074_ok]
  decide +kernel
def t28807 : CertTree := (.branch false t54065 [(2,t54066),(4,t54067),(7,t54068),(9,t54069)])
theorem t28807_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,8,0,2,0,3] [] [] t28807 = true := by
  dsimp only [t28807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54065_ok,t54066_ok,t54067_ok,t54068_ok,t54069_ok]
  decide +kernel
def t28806 : CertTree := (.branch false t54060 [(2,t54061),(6,t54062),(7,t54063),(9,t54064)])
theorem t28806_ok : checkTreeNode 12 85 9 [1,5,0,7,8,4,0,0,2,0,3] [] [] t28806 = true := by
  dsimp only [t28806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54060_ok,t54061_ok,t54062_ok,t54063_ok,t54064_ok]
  decide +kernel
def t28805 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28805_ok : checkTreeNode 12 85 9 [1,5,8,7,0,4,0,0,2,0,3] [] [] t28805 = true := by
  decide +kernel
def t28804 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28804_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,0,2,0,3] [8] [] t28804 = true := by
  decide +kernel
def t28803 : CertTree := (.conflictDup 0 3 8 11)
theorem t28803_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,0,2,8,3] [] [] t28803 = true := by
  decide +kernel
def t28802 : CertTree := (.dual 5001 [(682,p 0x172d4916a41324e61e68a41842082102),(227,p 0x2e5a921ce71a2108)] [])
theorem t28802_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,8,2,0,3] [] [] t28802 = true := by
  decide +kernel
def t28801 : CertTree := (.conflictDup 1 3 5 7)
theorem t28801_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,8,0,2,0,3] [] [] t28801 = true := by
  decide +kernel
def t28800 : CertTree := (.conflictDup 1 3 4 6)
theorem t28800_ok : checkTreeNode 12 85 9 [1,5,7,0,8,4,0,0,2,0,3] [] [] t28800 = true := by
  decide +kernel
def t28799 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t28799_ok : checkTreeNode 12 85 9 [1,5,7,8,0,4,0,0,2,0,3] [] [] t28799 = true := by
  decide +kernel
def t28798 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28798_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,0,2,0,3] [8] [] t28798 = true := by
  decide +kernel
def t14554 : CertTree := (.conflictDup 7 9 9 11)
theorem t14554_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,7,2,6,3] [] [] t14554 = true := by
  decide +kernel
def t14553 : CertTree := (.conflictDup 5 7 8 11)
theorem t14553_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,7,0,2,6,3] [] [] t14553 = true := by
  decide +kernel
def t14552 : CertTree := (.conflictDup 4 6 8 11)
theorem t14552_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,0,0,2,6,3] [] [] t14552 = true := by
  decide +kernel
def t14551 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t14551_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,0,0,2,6,3] [] [] t14551 = true := by
  decide +kernel
def t14550 : CertTree := (.conflictDup 0 2 8 10)
theorem t14550_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,0,0,2,6,3] [] [] t14550 = true := by
  decide +kernel
def t14549 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t14549_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,0,2,6,3] [7] [] t14549 = true := by
  decide +kernel
def t14548 : CertTree := (.conflictDup 5 7 9 11)
theorem t14548_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,0,2,7,3] [] [] t14548 = true := by
  decide +kernel
def t14547 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t14547_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,7,2,0,3] [] [] t14547 = true := by
  decide +kernel
def t14546 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14546_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,6,0,2,0,3] [] [] t14546 = true := by
  decide +kernel
def t14545 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14545_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,6,0,2,0,3] [] [] t14545 = true := by
  decide +kernel
def t14544 : CertTree := (.dual 9999 [(370,p 0x172d492e5a0e2d062678e41862083102),(371,p 0x172d492a4a0e25061e68a41842082102),(1111,p 0xb96a4894206922106)] [])
theorem t14544_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,6,0,2,0,3] [] [] t14544 = true := by
  decide +kernel
def t14543 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14543_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,0,2,0,3] [7] [] t14543 = true := by
  decide +kernel
def t14542 : CertTree := (.conflictDup 4 6 9 11)
theorem t14542_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,0,2,7,3] [] [] t14542 = true := by
  decide +kernel
def t14541 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14541_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,7,2,0,3] [] [] t14541 = true := by
  decide +kernel
def t14540 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14540_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,7,0,2,0,3] [] [] t14540 = true := by
  decide +kernel
def t14539 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t14539_ok : checkTreeNode 12 85 8 [1,0,5,7,6,4,0,0,2,0,3] [] [] t14539 = true := by
  decide +kernel
def t14538 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t14538_ok : checkTreeNode 12 85 8 [1,7,5,0,6,4,0,0,2,0,3] [] [] t14538 = true := by
  decide +kernel
def t14537 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14537_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,0,2,0,3] [7] [] t14537 = true := by
  decide +kernel
def t14536 : CertTree := (.branch false t28828 [(3,t28829),(4,t28830),(6,t28831),(7,t28832),(9,t28833)])
theorem t14536_ok : checkTreeNode 12 85 8 [1,6,5,0,0,4,0,0,2,0,3] [] [] t14536 = true := by
  dsimp only [t14536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28828_ok,t28829_ok,t28830_ok,t28831_ok,t28832_ok,t28833_ok]
  decide +kernel
def t14535 : CertTree := (.branch false t28822 [(2,t28823),(3,t28824),(4,t28825),(6,t28826),(7,t28827)])
theorem t14535_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,0,2,7,3] [] [] t14535 = true := by
  dsimp only [t14535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28822_ok,t28823_ok,t28824_ok,t28825_ok,t28826_ok,t28827_ok]
  decide +kernel
def t14534 : CertTree := (.dual 10002 [(1111,p 0x2e5a922d482649cc3cd2c418820c2),(556,p 0x2e5a922d482639cc34d24318818c2)] [])
theorem t14534_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,7,2,0,3] [] [] t14534 = true := by
  decide +kernel
def t14533 : CertTree := (.branch false t28816 [(2,t28817),(3,t28818),(4,t28819),(7,t28820),(9,t28821)])
theorem t14533_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,7,0,2,0,3] [] [] t14533 = true := by
  dsimp only [t14533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28816_ok,t28817_ok,t28818_ok,t28819_ok,t28820_ok,t28821_ok]
  decide +kernel
def t14532 : CertTree := (.branch false t28810 [(2,t28811),(3,t28812),(6,t28813),(7,t28814),(9,t28815)])
theorem t14532_ok : checkTreeNode 12 85 8 [1,5,0,0,7,4,0,0,2,0,3] [] [] t14532 = true := by
  dsimp only [t14532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28810_ok,t28811_ok,t28812_ok,t28813_ok,t28814_ok,t28815_ok]
  decide +kernel
def t14531 : CertTree := (.branch false t28804 [(2,t28805),(4,t28806),(6,t28807),(7,t28808),(9,t28809)])
theorem t14531_ok : checkTreeNode 12 85 8 [1,5,0,7,0,4,0,0,2,0,3] [] [] t14531 = true := by
  dsimp only [t14531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28804_ok,t28805_ok,t28806_ok,t28807_ok,t28808_ok,t28809_ok]
  decide +kernel
def t14530 : CertTree := (.branch false t28798 [(3,t28799),(4,t28800),(6,t28801),(7,t28802),(9,t28803)])
theorem t14530_ok : checkTreeNode 12 85 8 [1,5,7,0,0,4,0,0,2,0,3] [] [] t14530 = true := by
  dsimp only [t14530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28798_ok,t28799_ok,t28800_ok,t28801_ok,t28802_ok,t28803_ok]
  decide +kernel
def t14529 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14529_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,0,2,0,3] [7] [] t14529 = true := by
  decide +kernel
def t6779 : CertTree := (.branch false t14549 [(1,t14550),(3,t14551),(4,t14552),(6,t14553),(7,t14554)])
theorem t6779_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,0,2,6,3] [] [] t6779 = true := by
  dsimp only [t6779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14549_ok,t14550_ok,t14551_ok,t14552_ok,t14553_ok,t14554_ok]
  decide +kernel
def t6778 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t6778_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,6,2,0,3] [] [] t6778 = true := by
  decide +kernel
def t6777 : CertTree := (.branch false t14543 [(1,t14544),(3,t14545),(4,t14546),(7,t14547),(9,t14548)])
theorem t6777_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,6,0,2,0,3] [] [] t6777 = true := by
  dsimp only [t6777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14543_ok,t14544_ok,t14545_ok,t14546_ok,t14547_ok,t14548_ok]
  decide +kernel
def t6776 : CertTree := (.branch false t14537 [(1,t14538),(3,t14539),(6,t14540),(7,t14541),(9,t14542)])
theorem t6776_ok : checkTreeNode 12 85 7 [1,0,5,0,6,4,0,0,2,0,3] [] [] t6776 = true := by
  dsimp only [t6776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14537_ok,t14538_ok,t14539_ok,t14540_ok,t14541_ok,t14542_ok]
  decide +kernel
def t6775 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6775_ok : checkTreeNode 12 85 7 [1,0,5,6,0,4,0,0,2,0,3] [] [] t6775 = true := by
  decide +kernel
def t6774 : CertTree := (.advance 0 2 t14536)
theorem t6774_ok : checkTreeNode 12 85 7 [1,6,5,0,0,4,0,0,2,0,3] [] [] t6774 = true := by
  dsimp only [t6774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14536_ok]
  decide +kernel
def t6773 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t6773_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,0,2,0,3] [6] [] t6773 = true := by
  decide +kernel
def t6772 : CertTree := (.branch false t14529 [(2,t14530),(3,t14531),(4,t14532),(6,t14533),(7,t14534),(9,t14535)])
theorem t6772_ok : checkTreeNode 12 85 7 [1,5,0,0,0,4,0,0,2,0,3] [] [] t6772 = true := by
  dsimp only [t6772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14529_ok,t14530_ok,t14531_ok,t14532_ok,t14533_ok,t14534_ok,t14535_ok]
  decide +kernel
def t2549 : CertTree := (.branch false t6773 [(1,t6774),(3,t6775),(4,t6776),(6,t6777),(7,t6778),(9,t6779)])
theorem t2549_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,0,2,0,3] [] [] t2549 = true := by
  dsimp only [t2549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6773_ok,t6774_ok,t6775_ok,t6776_ok,t6777_ok,t6778_ok,t6779_ok]
  decide +kernel
def t2548 : CertTree := (.advance 0 2 t6772)
theorem t2548_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,0,2,0,3] [] [] t2548 = true := by
  dsimp only [t2548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6772_ok]
  decide +kernel
end Pure12L85
