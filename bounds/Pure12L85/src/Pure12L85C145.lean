import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t80130 : CertTree := (.conflictDup 6 8 9 11)
theorem t80130_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,10,4,9,8,6] [] [] t80130 = true := by
  decide +kernel
def t80129 : CertTree := (.conflictDup 3 5 8 10)
theorem t80129_ok : checkTreeNode 12 85 11 [1,2,0,10,7,5,0,4,9,8,6] [] [] t80129 = true := by
  decide +kernel
def t80128 : CertTree := (.conflictDup 0 3 7 9)
theorem t80128_ok : checkTreeNode 12 85 11 [1,2,10,0,7,5,0,4,9,8,6] [] [] t80128 = true := by
  decide +kernel
def t80127 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80127_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,4,9,8,6] [10] [] t80127 = true := by
  decide +kernel
def t44301 : CertTree := (.conflictDup 7 9 9 11)
theorem t44301_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,4,9,7,6] [] [] t44301 = true := by
  decide +kernel
def t44300 : CertTree := (.conflictDup 6 8 9 11)
theorem t44300_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,9,4,0,7,6] [] [] t44300 = true := by
  decide +kernel
def t44299 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t44299_ok : checkTreeNode 12 85 10 [1,2,8,0,9,5,0,4,0,7,6] [] [] t44299 = true := by
  decide +kernel
def t44298 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t44298_ok : checkTreeNode 12 85 10 [1,2,8,9,0,5,0,4,0,7,6] [] [] t44298 = true := by
  decide +kernel
def t44297 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t44297_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,4,0,7,6] [9] [] t44297 = true := by
  decide +kernel
def t44296 : CertTree := (.branch false t80127 [(2,t80128),(3,t80129),(6,t80130)])
theorem t44296_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,4,9,8,6] [] [] t44296 = true := by
  dsimp only [t44296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80127_ok,t80128_ok,t80129_ok,t80130_ok]
  decide +kernel
def t44295 : CertTree := (.conflictDup 5 7 9 11)
theorem t44295_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,4,0,8,6] [] [] t44295 = true := by
  decide +kernel
def t44294 : CertTree := (.dual 9998 [(278,p 0x5cb4a0b94730939441c834618830c2),(555,p 0x5cb4a0a92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t44294_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,4,0,8,6] [] [] t44294 = true := by
  decide +kernel
def t44293 : CertTree := (.conflictDup 0 3 4 6)
theorem t44293_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,4,0,8,6] [] [] t44293 = true := by
  decide +kernel
def t44292 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44292_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,4,0,8,6] [9] [] t44292 = true := by
  decide +kernel
def t22400 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22400_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,4,8,7,6] [] [] t22400 = true := by
  decide +kernel
def t22399 : CertTree := (.conflictDup 5 7 9 11)
theorem t22399_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,4,0,7,6] [] [] t22399 = true := by
  decide +kernel
def t22398 : CertTree := (.conflictDup 4 6 9 11)
theorem t22398_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,4,0,7,6] [] [] t22398 = true := by
  decide +kernel
def t22397 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t22397_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,4,0,7,6] [] [] t22397 = true := by
  decide +kernel
def t22396 : CertTree := (.branch false t44297 [(3,t44298),(4,t44299),(6,t44300),(8,t44301)])
theorem t22396_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,4,0,7,6] [] [] t22396 = true := by
  dsimp only [t22396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44297_ok,t44298_ok,t44299_ok,t44300_ok,t44301_ok]
  decide +kernel
def t22395 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22395_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,4,0,7,6] [8] [] t22395 = true := by
  decide +kernel
def t22394 : CertTree := (.branch false t44292 [(2,t44293),(3,t44294),(6,t44295),(8,t44296)])
theorem t22394_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,4,0,8,6] [] [] t22394 = true := by
  dsimp only [t22394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44292_ok,t44293_ok,t44294_ok,t44295_ok,t44296_ok]
  decide +kernel
def t22393 : CertTree := (.conflictDup 4 6 7 9)
theorem t22393_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,4,8,0,6] [] [] t22393 = true := by
  decide +kernel
def t22392 : CertTree := (.conflictDup 4 6 6 8)
theorem t22392_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,4,0,0,6] [] [] t22392 = true := by
  decide +kernel
def t22391 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t22391_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,4,0,0,6] [] [] t22391 = true := by
  decide +kernel
def t22390 : CertTree := (.dual 10003 [(370,p 0x175cb4a0b96730939488c41862083102),(371,p 0x175cb4a0a94730939478c41862083102),(1111,p 0x2a4a52),(2222,p 0x5294)] [])
theorem t22390_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,4,0,0,6] [] [] t22390 = true := by
  decide +kernel
def t22389 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t22389_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,4,0,0,6] [8] [] t22389 = true := by
  decide +kernel
def t10832 : CertTree := (.branch false t22395 [(2,t22396),(3,t22397),(4,t22398),(6,t22399),(8,t22400)])
theorem t10832_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,4,0,7,6] [] [] t10832 = true := by
  dsimp only [t10832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22395_ok,t22396_ok,t22397_ok,t22398_ok,t22399_ok,t22400_ok]
  decide +kernel
def t10831 : CertTree := (.dual 20 [(1,p 0x2e5a922d482649cc44d2c418820c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(1,p 0x2e5a922d482641cc3cd24418820c2),(2,p 0xa528294a)] [])
theorem t10831_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,4,7,0,6] [] [] t10831 = true := by
  decide +kernel
def t10830 : CertTree := (.dual 10002 [(444,p 0x2eb96940b49c524c4512c518828c2),(445,p 0x2eb96940b49c4a4c44f2c518828c2),(667,p 0x2e4a522c91c318818c2)] [])
theorem t10830_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,4,0,0,6] [] [] t10830 = true := by
  decide +kernel
def t10829 : CertTree := (.branch false t22389 [(2,t22390),(3,t22391),(6,t22392),(8,t22393),(9,t22394)])
theorem t10829_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,4,0,0,6] [] [] t10829 = true := by
  dsimp only [t10829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22389_ok,t22390_ok,t22391_ok,t22392_ok,t22393_ok,t22394_ok]
  decide +kernel
def t10828 : CertTree := (.dual 10003 [(417,p 0x2eb9694172ce622414834618830c2),(833,p 0x2eb96941120e61e314824418820c2),(833,p 0x5294)] [])
theorem t10828_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,4,0,0,6] [] [] t10828 = true := by
  decide +kernel
def t10827 : CertTree := (.dual 33 [(1,p 0x2eb96941324e62268c41862083102),(3,p 0x2eb94941120e61a58841842082102),(3,p 0x2e99294111ce61a2108),(1,p 0x2e992940f1ce61a2108),(2,p 0x2e4a521ce71a2108)] [])
theorem t10827_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,4,0,0,6] [] [] t10827 = true := by
  decide +kernel
def t10826 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10826_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,4,0,0,6] [7] [] t10826 = true := by
  decide +kernel
def t4427 : CertTree := (.branch false t10826 [(2,t10827),(3,t10828),(4,t10829),(6,t10830),(8,t10831),(9,t10832)])
theorem t4427_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,4,0,0,6] [] [] t4427 = true := by
  dsimp only [t4427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10826_ok,t10827_ok,t10828_ok,t10829_ok,t10830_ok,t10831_ok,t10832_ok]
  decide +kernel
def t4426 : CertTree := (.dual 9999 [(435,p 0xb96b5172d282a49cc44d34618828c2),(869,p 0xb96b5172d282641cc44d24418820c2),(1739,p 0x5ad6)] [])
theorem t4426_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,4,0,6,0] [] [] t4426 = true := by
  decide +kernel
def t4425 : CertTree := (.dual 9999 [(435,p 0xbae5a922d482a49cc44d34618828c2),(869,p 0xbae5a922d482641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4425_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,4,6,0,0] [] [] t4425 = true := by
  decide +kernel
def t4424 : CertTree := (.dual 9999 [(435,p 0xbaeb96940a49c4a4c44d34618828c2),(869,p 0x5d75cb4a04a4e44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4424_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,6,4,0,0,0] [] [] t4424 = true := by
  decide +kernel
def t4423 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e610728d34618828c2),(869,p 0xbaeb96941320e610728d24418820c2),(1739,p 0x2e5294)] [])
theorem t4423_ok : checkTreeNode 12 85 7 [1,2,0,0,6,5,0,4,0,0,0] [] [] t4423 = true := by
  decide +kernel
def t4422 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e622314834618828c2),(869,p 0xbaeb96941320e622314824418820c2),(1739,p 0x2e5294)] [])
theorem t4422_ok : checkTreeNode 12 85 7 [1,2,0,6,0,5,0,4,0,0,0] [] [] t4422 = true := by
  decide +kernel
def t4421 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e62268c41862082902),(869,p 0xbaeb96941320e62268841842082102),(1739,p 0x2e5294)] [])
theorem t4421_ok : checkTreeNode 12 85 7 [1,2,6,0,0,5,0,4,0,0,0] [] [] t4421 = true := by
  decide +kernel
def t4420 : CertTree := (.dual 48 [(2,p 0x175d72d282e49cc44f34518828c2),(1,p 0x175d72d282641cc3cd2c418820c2),(2,p 0x175d72d282241cc3cd24418820c2),(3,p 0x5d72d292239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t4420_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,4,0,0,0] [6] [] t4420 = true := by
  decide +kernel
def t1544 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d344d2c418820c2),(1072,p 0x175cb5245a904d13cd2c418820c2),(357,p 0x17294a1a314a),(357,p 0x5ca528294a)] [])
theorem t1544_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,4,5,0,0] [] [] t1544 = true := by
  decide +kernel
def t1543 : CertTree := (.dual 9999 [(952,p 0x175d72d2816939344f2c518828c2),(477,p 0x2eb9294912c91c318818c2),(1428,p 0x2e5294)] [])
theorem t1543_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,5,4,0,0,0] [] [] t1543 = true := by
  decide +kernel
def t1542 : CertTree := (.branch false t4420 [(2,t4421),(3,t4422),(4,t4423),(6,t4424),(8,t4425),(9,t4426),(10,t4427)])
theorem t1542_ok : checkTreeNode 12 85 6 [1,2,0,0,0,5,0,4,0,0,0] [] [] t1542 = true := by
  dsimp only [t1542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4420_ok,t4421_ok,t4422_ok,t4423_ok,t4424_ok,t4425_ok,t4426_ok,t4427_ok]
  decide +kernel
def t1541 : CertTree := (.dual 9 [(1,p 0x175d72d282a990628d2c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t1541_ok : checkTreeNode 12 85 6 [1,2,0,0,5,0,0,4,0,0,0] [] [] t1541 = true := by
  decide +kernel
def t1540 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414834618828c2),(2,p 0x175d72d282689e31482c418820c2),(2,p 0x2e5294)] [])
theorem t1540_ok : checkTreeNode 12 85 6 [1,2,0,5,0,0,0,4,0,0,0] [] [] t1540 = true := by
  decide +kernel
end Pure12L85
