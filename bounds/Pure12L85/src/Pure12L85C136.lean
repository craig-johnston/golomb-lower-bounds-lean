import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t42993 : CertTree := (.dual 42 [(2,p 0x1728e622414834618830c2),(2,p 0x1320e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] [])
theorem t42993_ok : checkTreeNode 12 85 10 [1,2,0,4,0,5,0,9,8,7,6] [] [] t42993 = true := by
  decide +kernel
def t42992 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t42992_ok : checkTreeNode 12 85 10 [1,2,0,4,0,5,9,0,8,7,6] [] [] t42992 = true := by
  decide +kernel
def t42991 : CertTree := (.conflictDup 3 5 9 11)
theorem t42991_ok : checkTreeNode 12 85 10 [1,2,0,4,9,5,0,0,8,7,6] [] [] t42991 = true := by
  decide +kernel
def t42990 : CertTree := (.conflictDup 2 4 9 11)
theorem t42990_ok : checkTreeNode 12 85 10 [1,2,9,4,0,5,0,0,8,7,6] [] [] t42990 = true := by
  decide +kernel
def t42989 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42989_ok : checkTreeNode 12 85 10 [1,2,0,4,0,5,0,0,8,7,6] [9] [] t42989 = true := by
  decide +kernel
def t21626 : CertTree := (.branch false t42989 [(2,t42990),(4,t42991),(6,t42992),(7,t42993)])
theorem t21626_ok : checkTreeNode 12 85 9 [1,2,0,4,0,5,0,0,8,7,6] [] [] t21626 = true := by
  dsimp only [t21626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42989_ok,t42990_ok,t42991_ok,t42992_ok,t42993_ok]
  decide +kernel
def t21625 : CertTree := (.dual 10003 [(417,p 0xb96941728e622414834618830c2),(416,p 0xb96941320e61e314824418820c2),(417,p 0xb96941120e61e314824418820c2)] [])
theorem t21625_ok : checkTreeNode 12 85 9 [1,2,0,4,0,5,0,8,0,7,6] [] [] t21625 = true := by
  decide +kernel
def t21624 : CertTree := (.conflictDup 5 7 9 11)
theorem t21624_ok : checkTreeNode 12 85 9 [1,2,0,4,0,5,8,0,0,7,6] [] [] t21624 = true := by
  decide +kernel
def t21623 : CertTree := (.conflictDup 4 6 9 11)
theorem t21623_ok : checkTreeNode 12 85 9 [1,2,0,4,8,5,0,0,0,7,6] [] [] t21623 = true := by
  decide +kernel
def t21622 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t21622_ok : checkTreeNode 12 85 9 [1,2,8,4,0,5,0,0,0,7,6] [] [] t21622 = true := by
  decide +kernel
def t21621 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21621_ok : checkTreeNode 12 85 9 [1,2,0,4,0,5,0,0,0,7,6] [8] [] t21621 = true := by
  decide +kernel
def t10454 : CertTree := (.branch false t21621 [(2,t21622),(4,t21623),(6,t21624),(7,t21625),(8,t21626)])
theorem t10454_ok : checkTreeNode 12 85 8 [1,2,0,4,0,5,0,0,0,7,6] [] [] t10454 = true := by
  dsimp only [t10454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21621_ok,t21622_ok,t21623_ok,t21624_ok,t21625_ok,t21626_ok]
  decide +kernel
def t10453 : CertTree := (.dual 34 [(1,p 0x2e5a925d728e622414834618830c2),(1,p 0x2e5a925d524e61e394834518828c2),(2,p 0x2e5a9255320e61e314824418820c2)] [])
theorem t10453_ok : checkTreeNode 12 85 8 [1,2,0,4,0,5,0,0,7,0,6] [] [] t10453 = true := by
  decide +kernel
def t10452 : CertTree := (.dual 9996 [(333,p 0x2eb9694172ce626414834618830c2),(1000,p 0x2eb94941120e61e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10452_ok : checkTreeNode 12 85 8 [1,2,0,4,0,5,0,7,0,0,6] [] [] t10452 = true := by
  decide +kernel
def t10451 : CertTree := (.dual 9996 [(333,p 0x2ebae5a0e2d0626414834618830c2),(1000,p 0x2ebaa420e21061e314824418820c2),(667,p 0x2a4a52)] [])
theorem t10451_ok : checkTreeNode 12 85 8 [1,2,0,4,0,5,7,0,0,0,6] [] [] t10451 = true := by
  decide +kernel
def t10450 : CertTree := (.dual 9996 [(333,p 0x2ebaeb96730939441c834618830c2),(1000,p 0x175d544839839ca24418820c2),(667,p 0x2a4a52)] [])
theorem t10450_ok : checkTreeNode 12 85 8 [1,2,0,4,7,5,0,0,0,0,6] [] [] t10450 = true := by
  decide +kernel
def t10449 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t10449_ok : checkTreeNode 12 85 8 [1,2,7,4,0,5,0,0,0,0,6] [] [] t10449 = true := by
  decide +kernel
def t10448 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10448_ok : checkTreeNode 12 85 8 [1,2,0,4,0,5,0,0,0,0,6] [7] [] t10448 = true := by
  decide +kernel
def t4259 : CertTree := (.branch false t10448 [(2,t10449),(4,t10450),(6,t10451),(7,t10452),(8,t10453),(9,t10454)])
theorem t4259_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,0,0,0,0,6] [] [] t4259 = true := by
  dsimp only [t4259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10448_ok,t10449_ok,t10450_ok,t10451_ok,t10452_ok,t10453_ok,t10454_ok]
  decide +kernel
def t4258 : CertTree := (.dual 9 [(1,p 0xb96b5175d524e61e39482c518828c2)] [])
theorem t4258_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,0,0,0,6,0] [] [] t4258 = true := by
  decide +kernel
def t4257 : CertTree := (.dual 8 [(1,p 0xbae5a925d520e61e39482c518820c2),(1,p 0x2e5294),(3,p 0x5ad6)] [])
theorem t4257_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,0,0,6,0,0] [] [] t4257 = true := by
  decide +kernel
def t4256 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e622314834618828c2),(869,p 0xbaeb96941320e622314824418820c2),(1739,p 0x2e5294)] [])
theorem t4256_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,0,6,0,0,0] [] [] t4256 = true := by
  decide +kernel
def t4255 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d062641483c718838c2),(784,p 0xbaebaa4a0e21061e314824418820c2),(197,p 0x2ebae9908388418394a1c318818c2),(98,p 0x5d7548420314a1c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4255_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,6,0,0,0,0] [] [] t4255 = true := by
  decide +kernel
def t4254 : CertTree := (.dual 10003 [(667,p 0xbaebaeb94730939439c834618830c2),(666,p 0x2ebaa99e39cc1c318818c2),(2000,p 0x2e5294)] [])
theorem t4254_ok : checkTreeNode 12 85 7 [1,2,0,4,6,5,0,0,0,0,0] [] [] t4254 = true := by
  decide +kernel
def t4253 : CertTree := (.dual 48 [(2,p 0xbaebaeb9273111ca40c51852882942),(1,p 0x2ebaeba641cc3c62902946),(2,p 0x175d75d120e61e3148),(3,p 0x175d74511ce61a2948),(1,p 0x2e5a9444739c294a),(15,p 0x5ad6)] [])
theorem t4253_ok : checkTreeNode 12 85 7 [1,2,6,4,0,5,0,0,0,0,0] [] [] t4253 = true := by
  decide +kernel
def t4252 : CertTree := (.dual 48 [(2,p 0x175d75d724e622394834518828c2),(1,p 0x175d75d320e61e31482c418820c2),(2,p 0x175d75d120e61e314824418820c2),(3,p 0x175d74511ce61a29481c318818c2),(1,p 0x2e5a9444739c294a),(15,p 0x5ad6)] [])
theorem t4252_ok : checkTreeNode 12 85 7 [1,2,0,4,0,5,0,0,0,0,0] [6] [] t4252 = true := by
  decide +kernel
def t1508 : CertTree := (.dual 9 [(1,p 0x175cb524baa99e39482c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t1508_ok : checkTreeNode 12 85 6 [1,2,0,4,0,0,0,0,5,0,0] [] [] t1508 = true := by
  decide +kernel
def t1507 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414834618828c2),(2,p 0x175d72d282689e31482c418820c2),(2,p 0x2e5294)] [])
theorem t1507_ok : checkTreeNode 12 85 6 [1,2,0,4,0,0,0,5,0,0,0] [] [] t1507 = true := by
  decide +kernel
def t1506 : CertTree := (.dual 9999 [(667,p 0x175d75ca41c99e39482c518828c2),(666,p 0x175d754941c89e394824418820c2),(2000,p 0x2e5294)] [])
theorem t1506_ok : checkTreeNode 12 85 6 [1,2,0,4,0,0,5,0,0,0,0] [] [] t1506 = true := by
  decide +kernel
def t1505 : CertTree := (.branch false t4252 [(2,t4253),(4,t4254),(6,t4255),(7,t4256),(8,t4257),(9,t4258),(10,t4259)])
theorem t1505_ok : checkTreeNode 12 85 6 [1,2,0,4,0,5,0,0,0,0,0] [] [] t1505 = true := by
  dsimp only [t1505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4252_ok,t4253_ok,t4254_ok,t4255_ok,t4256_ok,t4257_ok,t4258_ok,t4259_ok]
  decide +kernel
def t1504 : CertTree := (.dual 9999 [(690,p 0x175d75d74c8314398834518828c2),(344,p 0x175d75d33c731439882c518828c2),(345,p 0x2eba689e318c),(345,p 0x175494a4318c),(345,p 0x5ca528318c)] [])
theorem t1504_ok : checkTreeNode 12 85 6 [1,2,0,4,5,0,0,0,0,0,0] [] [] t1504 = true := by
  decide +kernel
def t1503 : CertTree := (.dual 48 [(2,p 0x175d75d74d11ca40c51852882942),(1,p 0x5d75d74d13c62902946),(2,p 0x2ebaeba289e3148),(3,p 0x2ebae8a279a2948),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t1503_ok : checkTreeNode 12 85 6 [1,2,5,4,0,0,0,0,0,0,0] [] [] t1503 = true := by
  decide +kernel
def t1502 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394834518828c2),(1,p 0x2ebaeba689e31482c418820c2),(2,p 0x2ebaeba289e314824418820c2),(3,p 0x2ebae8a279a29481c318818c2),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t1502_ok : checkTreeNode 12 85 6 [1,2,0,4,0,0,0,0,0,0,0] [5] [] t1502 = true := by
  decide +kernel
def t1501 : CertTree := (.dual 5 [(1,p 0x5d544839879a4883107),(2,p 0x3)] [])
theorem t1501_ok : checkTreeNode 12 85 5 [0,2,0,0,0,1,0,0,0,4,3] [] [] t1501 = true := by
  decide +kernel
end Pure12L85
