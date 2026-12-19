import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201443 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t201443_ok : checkTreeNode 12 85 14 [2,6,0,3,0,1,10,13,7,5,4] [] [] t201443 = true := by
  decide +kernel
def t201442 : CertTree := (.conflictDup 3 5 8 11)
theorem t201442_ok : checkTreeNode 12 85 14 [2,6,0,3,13,1,10,0,7,5,4] [] [] t201442 = true := by
  decide +kernel
def t201441 : CertTree := (.conflictDup 2 4 8 11)
theorem t201441_ok : checkTreeNode 12 85 14 [2,6,13,3,0,1,10,0,7,5,4] [] [] t201441 = true := by
  decide +kernel
def t201440 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201440_ok : checkTreeNode 12 85 14 [2,6,0,3,0,1,10,0,7,5,4] [13] [] t201440 = true := by
  decide +kernel
def t186200 : CertTree := (.conflictDup 0 3 7 9)
theorem t186200_ok : checkTreeNode 12 85 13 [2,6,7,0,10,1,0,3,12,5,4] [] [] t186200 = true := by
  decide +kernel
def t186199 : CertTree := (.conflictDup 0 3 6 8)
theorem t186199_ok : checkTreeNode 12 85 13 [2,6,7,0,10,1,12,3,0,5,4] [] [] t186199 = true := by
  decide +kernel
def t186198 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t186198_ok : checkTreeNode 12 85 13 [2,6,7,12,10,1,0,3,0,5,4] [] [] t186198 = true := by
  decide +kernel
def t186197 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186197_ok : checkTreeNode 12 85 13 [2,6,7,0,10,1,0,3,0,5,4] [12] [] t186197 = true := by
  decide +kernel
def t186196 : CertTree := (.branch false t201440 [(2,t201441),(4,t201442),(7,t201443)])
theorem t186196_ok : checkTreeNode 12 85 13 [2,6,0,3,0,1,10,0,7,5,4] [] [] t186196 = true := by
  dsimp only [t186196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201440_ok,t201441_ok,t201442_ok,t201443_ok]
  decide +kernel
def t157354 : CertTree := (.branch false t186197 [(3,t186198),(6,t186199),(8,t186200)])
theorem t157354_ok : checkTreeNode 12 85 12 [2,6,7,0,10,1,0,3,0,5,4] [] [] t157354 = true := by
  dsimp only [t157354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186197_ok,t186198_ok,t186199_ok,t186200_ok]
  decide +kernel
def t157353 : CertTree := (.advance 8 10 t186196)
theorem t157353_ok : checkTreeNode 12 85 12 [2,6,0,3,0,1,10,0,7,5,4] [] [] t157353 = true := by
  dsimp only [t157353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186196_ok]
  decide +kernel
def t117434 : CertTree := (.conflictDup 0 3 8 10)
theorem t117434_ok : checkTreeNode 12 85 11 [2,6,7,0,0,1,0,3,10,5,4] [] [] t117434 = true := by
  decide +kernel
def t117433 : CertTree := (.conflictDup 1 3 6 8)
theorem t117433_ok : checkTreeNode 12 85 11 [2,6,7,0,0,1,10,3,0,5,4] [] [] t117433 = true := by
  decide +kernel
def t117432 : CertTree := (.advance 4 6 t157354)
theorem t117432_ok : checkTreeNode 12 85 11 [2,6,7,0,10,1,0,3,0,5,4] [] [] t117432 = true := by
  dsimp only [t117432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157354_ok]
  decide +kernel
def t117431 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117431_ok : checkTreeNode 12 85 11 [2,6,7,10,0,1,0,3,0,5,4] [] [] t117431 = true := by
  decide +kernel
def t117430 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117430_ok : checkTreeNode 12 85 11 [2,6,7,0,0,1,0,3,0,5,4] [10] [] t117430 = true := by
  decide +kernel
def t117429 : CertTree := (.dual 10002 [(333,p 0x1324e61e394824418820c2),(1334,p 0x1120e61e314824418820c2),(333,p 0xf1ce61a3148)] [])
theorem t117429_ok : checkTreeNode 12 85 11 [2,6,0,3,0,1,0,10,7,5,4] [] [] t117429 = true := by
  decide +kernel
def t117428 : CertTree := (.advance 5 7 t157353)
theorem t117428_ok : checkTreeNode 12 85 11 [2,6,0,3,0,1,10,0,7,5,4] [] [] t117428 = true := by
  dsimp only [t117428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157353_ok]
  decide +kernel
def t117427 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t117427_ok : checkTreeNode 12 85 11 [2,6,0,3,10,1,0,0,7,5,4] [] [] t117427 = true := by
  decide +kernel
def t117426 : CertTree := (.conflictDup 1 3 8 11)
theorem t117426_ok : checkTreeNode 12 85 11 [2,6,10,3,0,1,0,0,7,5,4] [] [] t117426 = true := by
  decide +kernel
def t117425 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117425_ok : checkTreeNode 12 85 11 [2,6,0,3,0,1,0,0,7,5,4] [10] [] t117425 = true := by
  decide +kernel
def t78558 : CertTree := (.branch false t117430 [(3,t117431),(4,t117432),(6,t117433),(8,t117434)])
theorem t78558_ok : checkTreeNode 12 85 10 [2,6,7,0,0,1,0,3,0,5,4] [] [] t78558 = true := by
  dsimp only [t78558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117430_ok,t117431_ok,t117432_ok,t117433_ok,t117434_ok]
  decide +kernel
def t78557 : CertTree := (.conflictDup 0 3 8 10)
theorem t78557_ok : checkTreeNode 12 85 10 [2,5,8,0,0,1,0,3,9,6,4] [] [] t78557 = true := by
  decide +kernel
def t78556 : CertTree := (.conflictDup 5 7 9 11)
theorem t78556_ok : checkTreeNode 12 85 10 [2,5,8,0,0,1,9,3,0,6,4] [] [] t78556 = true := by
  decide +kernel
def t78555 : CertTree := (.conflictDup 4 6 9 11)
theorem t78555_ok : checkTreeNode 12 85 10 [2,5,8,0,9,1,0,3,0,6,4] [] [] t78555 = true := by
  decide +kernel
def t78554 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78554_ok : checkTreeNode 12 85 10 [2,5,8,9,0,1,0,3,0,6,4] [] [] t78554 = true := by
  decide +kernel
def t78553 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78553_ok : checkTreeNode 12 85 10 [2,5,8,0,0,1,0,3,0,6,4] [9] [] t78553 = true := by
  decide +kernel
def t78552 : CertTree := (.branch false t117425 [(2,t117426),(4,t117427),(6,t117428),(7,t117429)])
theorem t78552_ok : checkTreeNode 12 85 10 [2,6,0,3,0,1,0,0,7,5,4] [] [] t78552 = true := by
  dsimp only [t78552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117425_ok,t117426_ok,t117427_ok,t117428_ok,t117429_ok]
  decide +kernel
def t78551 : CertTree := (.dual 10003 [(278,p 0x172ce626494834618830c2),(1111,p 0x1120e61e314824418820c2)] [])
theorem t78551_ok : checkTreeNode 12 85 10 [2,5,0,3,0,1,0,9,8,6,4] [] [] t78551 = true := by
  decide +kernel
def t78550 : CertTree := (.conflictDup 5 7 9 11)
theorem t78550_ok : checkTreeNode 12 85 10 [2,5,0,3,0,1,9,0,8,6,4] [] [] t78550 = true := by
  decide +kernel
def t78549 : CertTree := (.conflictDup 4 6 9 11)
theorem t78549_ok : checkTreeNode 12 85 10 [2,5,0,3,9,1,0,0,8,6,4] [] [] t78549 = true := by
  decide +kernel
def t78548 : CertTree := (.conflictDup 1 3 8 10)
theorem t78548_ok : checkTreeNode 12 85 10 [2,5,9,3,0,1,0,0,8,6,4] [] [] t78548 = true := by
  decide +kernel
def t78547 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78547_ok : checkTreeNode 12 85 10 [2,5,0,3,0,1,0,0,8,6,4] [9] [] t78547 = true := by
  decide +kernel
def t42738 : CertTree := (.advance 9 11 t78558)
theorem t42738_ok : checkTreeNode 12 85 9 [2,6,7,0,0,1,0,3,0,5,4] [] [] t42738 = true := by
  dsimp only [t42738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78558_ok]
  decide +kernel
def t42737 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42737_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,0,3,8,6,4] [] [] t42737 = true := by
  decide +kernel
def t42736 : CertTree := (.dual 10005 [(301,p 0xb96940b49c5a4c4d144718838c2),(564,p 0xb96940a49c524c44d24418820c2),(451,p 0x4a5234924318818c2)] [])
theorem t42736_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,8,3,0,6,4] [] [] t42736 = true := by
  decide +kernel
def t42735 : CertTree := (.dual 10002 [(294,p 0xb9694172ce612729134618830c2),(441,p 0xb96941120e610728d34418820c2),(589,p 0xb96941120e60e728d24318818c2),(588,p 0x18c6)] [])
theorem t42735_ok : checkTreeNode 12 85 9 [2,5,0,0,8,1,0,3,0,6,4] [] [] t42735 = true := by
  decide +kernel
def t42734 : CertTree := (.dual 10001 [(259,p 0xb9694172ce626414834618830c2),(104,p 0xb96941528e622414834618830c2),(932,p 0xb96941120e61e314824418820c2),(52,p 0x44839818c6)] [])
theorem t42734_ok : checkTreeNode 12 85 9 [2,5,0,8,0,1,0,3,0,6,4] [] [] t42734 = true := by
  decide +kernel
def t42733 : CertTree := (.branch false t78553 [(3,t78554),(4,t78555),(6,t78556),(8,t78557)])
theorem t42733_ok : checkTreeNode 12 85 9 [2,5,8,0,0,1,0,3,0,6,4] [] [] t42733 = true := by
  dsimp only [t42733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78553_ok,t78554_ok,t78555_ok,t78556_ok,t78557_ok]
  decide +kernel
def t42732 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42732_ok : checkTreeNode 12 85 9 [2,5,0,0,0,1,0,3,0,6,4] [8] [] t42732 = true := by
  decide +kernel
def t42731 : CertTree := (.advance 9 11 t78552)
theorem t42731_ok : checkTreeNode 12 85 9 [2,6,0,3,0,1,0,0,7,5,4] [] [] t42731 = true := by
  dsimp only [t42731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78552_ok]
  decide +kernel
def t42730 : CertTree := (.branch false t78547 [(2,t78548),(4,t78549),(6,t78550),(7,t78551)])
theorem t42730_ok : checkTreeNode 12 85 9 [2,5,0,3,0,1,0,0,8,6,4] [] [] t42730 = true := by
  dsimp only [t42730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78547_ok,t78548_ok,t78549_ok,t78550_ok,t78551_ok]
  decide +kernel
def t42729 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t42729_ok : checkTreeNode 12 85 9 [2,5,0,3,0,1,0,8,0,6,4] [] [] t42729 = true := by
  decide +kernel
def t42728 : CertTree := (.dual 10002 [(294,p 0xbae5a0e2d062241483c618830c2),(441,p 0xbae4a0e25061e394824418820c2),(589,p 0xba6420e21061e314824418820c2),(588,p 0x4a52)] [])
theorem t42728_ok : checkTreeNode 12 85 9 [2,5,0,3,0,1,8,0,0,6,4] [] [] t42728 = true := by
  decide +kernel
def t42727 : CertTree := (.dual 9998 [(833,p 0xbae992730839439c834618830c2),(1250,p 0x2689e39cc),(1250,p 0x264210),(834,p 0x4a52)] [])
theorem t42727_ok : checkTreeNode 12 85 9 [2,5,0,3,8,1,0,0,0,6,4] [] [] t42727 = true := by
  decide +kernel
def t42726 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t42726_ok : checkTreeNode 12 85 9 [2,5,8,3,0,1,0,0,0,6,4] [] [] t42726 = true := by
  decide +kernel
def t42725 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t42725_ok : checkTreeNode 12 85 9 [2,5,0,3,0,1,0,0,0,6,4] [8] [] t42725 = true := by
  decide +kernel
def t21418 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t21418_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,0,3,7,5,4] [] [] t21418 = true := by
  decide +kernel
def t21417 : CertTree := (.conflictDup 0 2 5 7)
theorem t21417_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,7,3,0,5,4] [] [] t21417 = true := by
  decide +kernel
def t21416 : CertTree := (.conflictDup 0 2 4 6)
theorem t21416_ok : checkTreeNode 12 85 8 [2,6,0,0,7,1,0,3,0,5,4] [] [] t21416 = true := by
  decide +kernel
def t21415 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t21415_ok : checkTreeNode 12 85 8 [2,6,0,7,0,1,0,3,0,5,4] [] [] t21415 = true := by
  decide +kernel
def t21414 : CertTree := (.advance 0 2 t42738)
theorem t21414_ok : checkTreeNode 12 85 8 [2,6,7,0,0,1,0,3,0,5,4] [] [] t21414 = true := by
  dsimp only [t21414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42738_ok]
  decide +kernel
def t21413 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t21413_ok : checkTreeNode 12 85 8 [2,6,0,0,0,1,0,3,0,5,4] [7] [] t21413 = true := by
  decide +kernel
def t21412 : CertTree := (.branch false t42732 [(2,t42733),(3,t42734),(4,t42735),(6,t42736),(8,t42737)])
theorem t21412_ok : checkTreeNode 12 85 8 [2,5,0,0,0,1,0,3,0,6,4] [] [] t21412 = true := by
  dsimp only [t21412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42732_ok,t42733_ok,t42734_ok,t42735_ok,t42736_ok,t42737_ok]
  decide +kernel
def t21411 : CertTree := (.advance 0 2 t42731)
theorem t21411_ok : checkTreeNode 12 85 8 [2,6,0,3,0,1,0,0,7,5,4] [] [] t21411 = true := by
  dsimp only [t21411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42731_ok]
  decide +kernel
def t21410 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t21410_ok : checkTreeNode 12 85 8 [2,6,0,3,0,1,0,7,0,5,4] [] [] t21410 = true := by
  decide +kernel
def t21409 : CertTree := (.conflictDup 0 2 5 7)
theorem t21409_ok : checkTreeNode 12 85 8 [2,6,0,3,0,1,7,0,0,5,4] [] [] t21409 = true := by
  decide +kernel
def t21408 : CertTree := (.conflictDup 0 2 4 6)
theorem t21408_ok : checkTreeNode 12 85 8 [2,6,0,3,7,1,0,0,0,5,4] [] [] t21408 = true := by
  decide +kernel
def t21407 : CertTree := (.dual 10001 [(238,p 0x2eba641cc3c72903146),(714,p 0x2eba641cc3c62902946),(238,p 0x2eba241cc3c62902946),(477,p 0x2e9a241cc3462902946),(952,p 0x39ce)] [])
theorem t21407_ok : checkTreeNode 12 85 8 [2,6,7,3,0,1,0,0,0,5,4] [] [] t21407 = true := by
  decide +kernel
def t21406 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21406_ok : checkTreeNode 12 85 8 [2,6,0,3,0,1,0,0,0,5,4] [7] [] t21406 = true := by
  decide +kernel
def t21405 : CertTree := (.branch false t42725 [(2,t42726),(4,t42727),(6,t42728),(7,t42729),(8,t42730)])
theorem t21405_ok : checkTreeNode 12 85 8 [2,5,0,3,0,1,0,0,0,6,4] [] [] t21405 = true := by
  dsimp only [t21405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42725_ok,t42726_ok,t42727_ok,t42728_ok,t42729_ok,t42730_ok]
  decide +kernel
def t10286 : CertTree := (.dual 2 [(1,p 0x4cf1ce61a48e18c4)] [])
theorem t10286_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,0,3,6,4] [] [] t10286 = true := by
  decide +kernel
def t10285 : CertTree := (.dual 25 [(1,p 0x2e5a922d482a49cc44d2c518820c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482641cc34d24418818c2)] [])
theorem t10285_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,6,3,0,4] [] [] t10285 = true := by
  decide +kernel
def t10284 : CertTree := (.conflictDup 0 2 5 7)
theorem t10284_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,6,0,3,0,4] [] [] t10284 = true := by
  decide +kernel
def t10283 : CertTree := (.conflictDup 0 2 4 6)
theorem t10283_ok : checkTreeNode 12 85 7 [2,5,0,0,6,1,0,0,3,0,4] [] [] t10283 = true := by
  decide +kernel
def t10282 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e61e394834418820c2),(2,p 0x5294)] [])
theorem t10282_ok : checkTreeNode 12 85 7 [2,5,0,6,0,1,0,0,3,0,4] [] [] t10282 = true := by
  decide +kernel
def t10281 : CertTree := (.dual 10002 [(146,p 0x2e5a925d324e62678e41862083102),(391,p 0x2e5a925d324e61e68a41842082102),(146,p 0x2e5a9255324e61e68841842082102),(390,p 0x2e5a9255320e61e68841842082102),(244,p 0x172d492678e730f34420c2104),(781,p 0x2e5a924cf1ce61a2108)] [])
theorem t10281_ok : checkTreeNode 12 85 7 [2,5,6,0,0,1,0,0,3,0,4] [] [] t10281 = true := by
  decide +kernel
def t10280 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10280_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,0,3,0,4] [6] [] t10280 = true := by
  decide +kernel
def t10279 : CertTree := (.conflictDup 7 9 9 11)
theorem t10279_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,3,6,5,4] [] [] t10279 = true := by
  decide +kernel
def t10278 : CertTree := (.conflictDup 6 8 9 11)
theorem t10278_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,6,3,0,5,4] [] [] t10278 = true := by
  decide +kernel
def t10277 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t10277_ok : checkTreeNode 12 85 7 [2,0,0,0,6,1,0,3,0,5,4] [] [] t10277 = true := by
  decide +kernel
def t10276 : CertTree := (.dual 17 [(1,p 0x172d282e51cc4482906962882),(1,p 0x172d282241cc3462905922082)] [])
theorem t10276_ok : checkTreeNode 12 85 7 [2,0,0,6,0,1,0,3,0,5,4] [] [] t10276 = true := by
  decide +kernel
def t10275 : CertTree := (.dual 8 [(1,p 0x172d282649cc44d1883122082)] [])
theorem t10275_ok : checkTreeNode 12 85 7 [2,0,6,0,0,1,0,3,0,5,4] [] [] t10275 = true := by
  decide +kernel
def t10274 : CertTree := (.branch false t21413 [(2,t21414),(3,t21415),(4,t21416),(6,t21417),(8,t21418)])
theorem t10274_ok : checkTreeNode 12 85 7 [2,6,0,0,0,1,0,3,0,5,4] [] [] t10274 = true := by
  dsimp only [t10274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21413_ok,t21414_ok,t21415_ok,t21416_ok,t21417_ok,t21418_ok]
  decide +kernel
def t10273 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10273_ok : checkTreeNode 12 85 7 [2,0,0,0,0,1,0,3,0,5,4] [6] [] t10273 = true := by
  decide +kernel
def t10272 : CertTree := (.advance 0 2 t21412)
theorem t10272_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,3,0,6,4] [] [] t10272 = true := by
  dsimp only [t10272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21412_ok]
  decide +kernel
def t10271 : CertTree := (.dual 25 [(1,p 0x2e5a922d482a49cc44d2c518820c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482641cc34d24418818c2)] [])
theorem t10271_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,3,6,0,4] [] [] t10271 = true := by
  decide +kernel
def t10270 : CertTree := (.conflictDup 0 2 5 7)
theorem t10270_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,6,3,0,0,4] [] [] t10270 = true := by
  decide +kernel
def t10269 : CertTree := (.conflictDup 0 2 4 6)
theorem t10269_ok : checkTreeNode 12 85 7 [2,5,0,0,6,1,0,3,0,0,4] [] [] t10269 = true := by
  decide +kernel
def t10268 : CertTree := (.dual 10004 [(556,p 0x2eb96941728e622414834618830c2),(555,p 0x2eb96941320e61a314824418820c2),(1667,p 0x5294)] [])
theorem t10268_ok : checkTreeNode 12 85 7 [2,5,0,6,0,1,0,3,0,0,4] [] [] t10268 = true := by
  decide +kernel
def t10267 : CertTree := (.dual 8 [(1,p 0x2eb96941324e62268c41842082102)] [])
theorem t10267_ok : checkTreeNode 12 85 7 [2,5,6,0,0,1,0,3,0,0,4] [] [] t10267 = true := by
  decide +kernel
def t10266 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t10266_ok : checkTreeNode 12 85 7 [2,5,0,0,0,1,0,3,0,0,4] [6] [] t10266 = true := by
  decide +kernel
def t10265 : CertTree := (.dual 8 [(1,p 0xba649cc3c72906922082)] [])
theorem t10265_ok : checkTreeNode 12 85 7 [2,0,0,3,0,1,0,0,6,5,4] [] [] t10265 = true := by
  decide +kernel
def t10264 : CertTree := (.dual 17 [(1,p 0x172d282e51cc4482906962882),(1,p 0x172d282241cc3462905922082)] [])
theorem t10264_ok : checkTreeNode 12 85 7 [2,0,0,3,0,1,0,6,0,5,4] [] [] t10264 = true := by
  decide +kernel
def t10263 : CertTree := (.dual 8 [(1,p 0x1754941c4a0c3c72906922082),(1,p 0x1321080a1082)] [])
theorem t10263_ok : checkTreeNode 12 85 7 [2,0,0,3,0,1,6,0,0,5,4] [] [] t10263 = true := by
  decide +kernel
def t10262 : CertTree := (.conflictDup 3 5 9 11)
theorem t10262_ok : checkTreeNode 12 85 7 [2,0,0,3,6,1,0,0,0,5,4] [] [] t10262 = true := by
  decide +kernel
def t10261 : CertTree := (.conflictDup 2 4 9 11)
theorem t10261_ok : checkTreeNode 12 85 7 [2,0,6,3,0,1,0,0,0,5,4] [] [] t10261 = true := by
  decide +kernel
def t10260 : CertTree := (.branch false t21406 [(2,t21407),(4,t21408),(6,t21409),(7,t21410),(8,t21411)])
theorem t10260_ok : checkTreeNode 12 85 7 [2,6,0,3,0,1,0,0,0,5,4] [] [] t10260 = true := by
  dsimp only [t10260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21406_ok,t21407_ok,t21408_ok,t21409_ok,t21410_ok,t21411_ok]
  decide +kernel
def t10259 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t10259_ok : checkTreeNode 12 85 7 [2,0,0,3,0,1,0,0,0,5,4] [6] [] t10259 = true := by
  decide +kernel
def t10258 : CertTree := (.advance 0 2 t21405)
theorem t10258_ok : checkTreeNode 12 85 7 [2,5,0,3,0,1,0,0,0,6,4] [] [] t10258 = true := by
  dsimp only [t10258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21405_ok]
  decide +kernel
def t10257 : CertTree := (.dual 10003 [(1429,p 0x2e5a925d320e61e39482c418820c2),(1428,p 0x5294)] [])
theorem t10257_ok : checkTreeNode 12 85 7 [2,5,0,3,0,1,0,0,6,0,4] [] [] t10257 = true := by
  decide +kernel
def t10256 : CertTree := (.dual 10004 [(556,p 0x2eb96941728e622414834618830c2),(555,p 0x2eb96941320e61a314824418820c2),(1667,p 0x5294)] [])
theorem t10256_ok : checkTreeNode 12 85 7 [2,5,0,3,0,1,0,6,0,0,4] [] [] t10256 = true := by
  decide +kernel
def t10255 : CertTree := (.conflictDup 0 2 5 7)
theorem t10255_ok : checkTreeNode 12 85 7 [2,5,0,3,0,1,6,0,0,0,4] [] [] t10255 = true := by
  decide +kernel
def t10254 : CertTree := (.conflictDup 0 2 4 6)
theorem t10254_ok : checkTreeNode 12 85 7 [2,5,0,3,6,1,0,0,0,0,4] [] [] t10254 = true := by
  decide +kernel
def t10253 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t10253_ok : checkTreeNode 12 85 7 [2,5,6,3,0,1,0,0,0,0,4] [] [] t10253 = true := by
  decide +kernel
def t10252 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10252_ok : checkTreeNode 12 85 7 [2,5,0,3,0,1,0,0,0,0,4] [6] [] t10252 = true := by
  decide +kernel
def t4169 : CertTree := (.dual 10001 [(357,p 0x1754a39879e6922082),(357,p 0x174c939879a4922082),(715,p 0x133c739869a48e1882),(178,p 0x133c739869248e1882),(357,p 0x133c739869248a1082),(357,p 0x133c739869238a1082),(358,p 0x113c739869238a1082)] [])
theorem t4169_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,3,5,4] [] [] t4169 = true := by
  decide +kernel
def t4168 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t4168_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,5,3,0,4] [] [] t4168 = true := by
  decide +kernel
def t4167 : CertTree := (.dual 9999 [(392,p 0x5cb524b96838b4189a279e3882),(294,p 0x5cb524b96838b41899e6922082),(687,p 0x1729491238a1082),(1078,p 0xa52838a1082)] [])
theorem t4167_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,0,3,0,4] [] [] t4167 = true := by
  decide +kernel
def t4166 : CertTree := (.dual 10000 [(465,p 0x5cb524baa49cc24e51e69a3082),(233,p 0x5cb524ba639cc1ce51a58e1882),(232,p 0x5cb524ba639cc1ce51a38e1882),(233,p 0x5cb524a9e39cc1ce51a38e1882),(77,p 0x5cb52499e39cc1ce51a38e1882),(504,p 0x5cb52499e39cc1ce51638e1882),(78,p 0xb96a4931ce71638a1082),(38,p 0x2e5a924c739c38a1082)] [])
theorem t4166_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,0,3,0,4] [] [] t4166 = true := by
  decide +kernel
def t4165 : CertTree := (.dual 8 [(1,p 0x5cb524ba649cc3c72906922082),(2,p 0xa5281084)] [])
theorem t4165_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,0,3,0,4] [] [] t4165 = true := by
  decide +kernel
def t4164 : CertTree := (.dual 10006 [(26,p 0x5cb524bae59cc5cf1c831e3082),(25,p 0x5cb524bae59cc4cf1c831e3082),(26,p 0x5cb524bae59cc4cf1c831a3082),(969,p 0x5cb524ba649cc3cd1883122082),(281,p 0x5cb52499e39cc3c910830e1882),(280,p 0x5cb52489e39cc34910830e1882),(281,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4164_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,0,3,0,4] [] [] t4164 = true := by
  decide +kernel
def t4163 : CertTree := (.branch false t10280 [(2,t10281),(3,t10282),(4,t10283),(6,t10284),(7,t10285),(9,t10286)])
theorem t4163_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,0,3,0,4] [] [] t4163 = true := by
  dsimp only [t4163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10280_ok,t10281_ok,t10282_ok,t10283_ok,t10284_ok,t10285_ok,t10286_ok]
  decide +kernel
def t4162 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4162_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,0,3,0,4] [5] [] t4162 = true := by
  decide +kernel
def t4161 : CertTree := (.branch false t10273 [(1,t10274),(2,t10275),(3,t10276),(4,t10277),(6,t10278),(8,t10279)])
theorem t4161_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,3,0,5,4] [] [] t4161 = true := by
  dsimp only [t4161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10273_ok,t10274_ok,t10275_ok,t10276_ok,t10277_ok,t10278_ok,t10279_ok]
  decide +kernel
def t4160 : CertTree := (.dual 10002 [(333,p 0x5cb5245a904c939889a6922082),(667,p 0x5cb5245a904c839879a5922082),(667,p 0x5cb5245a904c839869a48e1882),(666,p 0x14a50a1082)] [])
theorem t4160_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,3,5,0,4] [] [] t4160 = true := by
  decide +kernel
def t4159 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t4159_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,5,3,0,0,4] [] [] t4159 = true := by
  decide +kernel
def t4158 : CertTree := (.dual 25 [(1,p 0x5d72d282641cc20e51a6962882),(3,p 0x5d72d282241cc20e51a58e1882)] [])
theorem t4158_ok : checkTreeNode 12 85 6 [2,0,0,0,5,1,0,3,0,0,4] [] [] t4158 = true := by
  decide +kernel
def t4157 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t4157_ok : checkTreeNode 12 85 6 [2,0,0,5,0,1,0,3,0,0,4] [] [] t4157 = true := by
  decide +kernel
def t4156 : CertTree := (.dual 8 [(1,p 0x5d72d282649cc44d1883122082),(2,p 0xa5281084)] [])
theorem t4156_ok : checkTreeNode 12 85 6 [2,0,5,0,0,1,0,3,0,0,4] [] [] t4156 = true := by
  decide +kernel
def t4155 : CertTree := (.branch false t10266 [(2,t10267),(3,t10268),(4,t10269),(6,t10270),(8,t10271),(9,t10272)])
theorem t4155_ok : checkTreeNode 12 85 6 [2,5,0,0,0,1,0,3,0,0,4] [] [] t4155 = true := by
  dsimp only [t4155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10266_ok,t10267_ok,t10268_ok,t10269_ok,t10270_ok,t10271_ok,t10272_ok]
  decide +kernel
def t4154 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4154_ok : checkTreeNode 12 85 6 [2,0,0,0,0,1,0,3,0,0,4] [5] [] t4154 = true := by
  decide +kernel
def t4153 : CertTree := (.branch false t10259 [(1,t10260),(2,t10261),(4,t10262),(6,t10263),(7,t10264),(8,t10265)])
theorem t4153_ok : checkTreeNode 12 85 6 [2,0,0,3,0,1,0,0,0,5,4] [] [] t4153 = true := by
  dsimp only [t4153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10259_ok,t10260_ok,t10261_ok,t10262_ok,t10263_ok,t10264_ok,t10265_ok]
  decide +kernel
def t4152 : CertTree := (.dual 8 [(1,p 0x5cb524ba649cc3c72906922082),(2,p 0xa5281084)] [])
theorem t4152_ok : checkTreeNode 12 85 6 [2,0,0,3,0,1,0,0,5,0,4] [] [] t4152 = true := by
  decide +kernel
def t4151 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t4151_ok : checkTreeNode 12 85 6 [2,0,0,3,0,1,0,5,0,0,4] [] [] t4151 = true := by
  decide +kernel
def t4150 : CertTree := (.dual 10003 [(714,p 0x5d75c941c4a0c3c72905922082),(715,p 0x5d754941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t4150_ok : checkTreeNode 12 85 6 [2,0,0,3,0,1,5,0,0,0,4] [] [] t4150 = true := by
  decide +kernel
def t4149 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t4149_ok : checkTreeNode 12 85 6 [2,0,0,3,5,1,0,0,0,0,4] [] [] t4149 = true := by
  decide +kernel
def t4148 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t4148_ok : checkTreeNode 12 85 6 [2,0,5,3,0,1,0,0,0,0,4] [] [] t4148 = true := by
  decide +kernel
def t4147 : CertTree := (.branch false t10252 [(2,t10253),(4,t10254),(6,t10255),(7,t10256),(8,t10257),(9,t10258)])
theorem t4147_ok : checkTreeNode 12 85 6 [2,5,0,3,0,1,0,0,0,0,4] [] [] t4147 = true := by
  dsimp only [t4147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10252_ok,t10253_ok,t10254_ok,t10255_ok,t10256_ok,t10257_ok,t10258_ok]
  decide +kernel
def t4146 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t4146_ok : checkTreeNode 12 85 6 [2,0,0,3,0,1,0,0,0,0,4] [5] [] t4146 = true := by
  decide +kernel
def t1465 : CertTree := (.branch false t4162 [(1,t4163),(2,t4164),(3,t4165),(4,t4166),(6,t4167),(7,t4168),(9,t4169)])
theorem t1465_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,3,0,4] [] [] t1465 = true := by
  dsimp only [t1465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4162_ok,t4163_ok,t4164_ok,t4165_ok,t4166_ok,t4167_ok,t4168_ok,t4169_ok]
  decide +kernel
def t1464 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t1464_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,3,4,0] [] [] t1464 = true := by
  decide +kernel
def t1463 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t1463_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,4,3,0,0] [] [] t1463 = true := by
  decide +kernel
def t1462 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t1462_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,4,0,3,0,0] [] [] t1462 = true := by
  decide +kernel
def t1461 : CertTree := (.dual 10006 [(167,p 0x175cb524bae59cc2ce51e69a3082),(389,p 0x175cb524baa49cc24e51e69a3082),(833,p 0x175cb524a9e39cc1ce51a38e1882),(278,p 0xbae5a924cf1ce61238e1882)] [])
theorem t1461_ok : checkTreeNode 12 85 5 [2,0,0,0,4,1,0,0,3,0,0] [] [] t1461 = true := by
  decide +kernel
def t1460 : CertTree := (.dual 10001 [(1111,p 0x175cb524ba649cc3c72905922082),(556,p 0x175cb52499e39cc34629048e1882),(555,p 0x17294a0a1082)] [])
theorem t1460_ok : checkTreeNode 12 85 5 [2,0,0,4,0,1,0,0,3,0,0] [] [] t1460 = true := by
  decide +kernel
def t1459 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t1459_ok : checkTreeNode 12 85 5 [2,0,4,0,0,1,0,0,3,0,0] [] [] t1459 = true := by
  decide +kernel
def t1458 : CertTree := (.dual 10 [(1,p 0x175cb524ba649cc3cd24418820c2),(1,p 0x175cb52499e39cc3cd24318818c2)] [])
theorem t1458_ok : checkTreeNode 12 85 5 [2,4,0,0,0,1,0,0,3,0,0] [] [] t1458 = true := by
  decide +kernel
def t1457 : CertTree := (.dual 48 [(2,p 0x2eb96a4975c939889e6962882),(1,p 0x2eb96a4974c839879a5922082),(2,p 0x2eb96a49744839879a4922082),(3,p 0x2eb96a49144739869638e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1457_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,3,0,0] [4] [] t1457 = true := by
  decide +kernel
def t1456 : CertTree := (.branch false t4154 [(1,t4155),(2,t4156),(3,t4157),(4,t4158),(6,t4159),(8,t4160),(9,t4161)])
theorem t1456_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,3,0,0,4] [] [] t1456 = true := by
  dsimp only [t1456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4154_ok,t4155_ok,t4156_ok,t4157_ok,t4158_ok,t4159_ok,t4160_ok,t4161_ok]
  decide +kernel
def t1455 : CertTree := (.dual 8 [(1,p 0x172d6a2e5a504c939889a6922082),(2,p 0xb5ac1084)] [])
theorem t1455_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,3,0,4,0] [] [] t1455 = true := by
  decide +kernel
def t1454 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t1454_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,3,4,0,0] [] [] t1454 = true := by
  decide +kernel
def t1453 : CertTree := (.dual 48 [(2,p 0x175d72d2816938949889e6962882),(1,p 0xbaeb96940949c79a5922082),(2,p 0x5d75cb4a079a4922082),(3,p 0x175cb4a469638e1882),(1,p 0xb96a50b10840a1082),(15,p 0x5ad6)] [])
theorem t1453_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,4,3,0,0,0] [] [] t1453 = true := by
  decide +kernel
def t1452 : CertTree := (.dual 10001 [(326,p 0x175d72d282e51cc24e52269a3082),(217,p 0x175d72d282641cc20e51a6962882),(653,p 0x175d72d282241cc20e51a58e1882),(326,p 0x5d74c94a038a1082),(326,p 0x5cb52838a1082),(543,p 0x17294a0a1082)] [])
theorem t1452_ok : checkTreeNode 12 85 5 [2,0,0,0,4,1,0,3,0,0,0] [] [] t1452 = true := by
  decide +kernel
def t1451 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t1451_ok : checkTreeNode 12 85 5 [2,0,0,4,0,1,0,3,0,0,0] [] [] t1451 = true := by
  decide +kernel
def t1450 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t1450_ok : checkTreeNode 12 85 5 [2,0,4,0,0,1,0,3,0,0,0] [] [] t1450 = true := by
  decide +kernel
def t1449 : CertTree := (.dual 8 [(1,p 0x175d72d282649cc44d34418820c2),(2,p 0x2e5294),(2,p 0x5ad6)] [])
theorem t1449_ok : checkTreeNode 12 85 5 [2,4,0,0,0,1,0,3,0,0,0] [] [] t1449 = true := by
  decide +kernel
def t1448 : CertTree := (.dual 48 [(2,p 0x2ebae5a505c939889e6962882),(1,p 0x2ebae5a504c839879a5922082),(2,p 0x2ebae5a5044839879a4922082),(3,p 0xbae5a5244739869638e1882),(1,p 0x172d4a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1448_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,3,0,0,0] [4] [] t1448 = true := by
  decide +kernel
def t1447 : CertTree := (.branch false t4146 [(1,t4147),(2,t4148),(4,t4149),(6,t4150),(7,t4151),(8,t4152),(9,t4153)])
theorem t1447_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,0,0,0,0,4] [] [] t1447 = true := by
  dsimp only [t1447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4146_ok,t4147_ok,t4148_ok,t4149_ok,t4150_ok,t4151_ok,t4152_ok,t4153_ok]
  decide +kernel
def t1446 : CertTree := (.dual 10003 [(1429,p 0x172d6a2eba641cc3c72905922082),(1428,p 0xb5ac1084)] [])
theorem t1446_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,0,0,0,4,0] [] [] t1446 = true := by
  decide +kernel
def t1445 : CertTree := (.dual 10001 [(1111,p 0x175cb524ba649cc3c72905922082),(556,p 0x175cb52499e39cc34629048e1882),(555,p 0x17294a0a1082)] [])
theorem t1445_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,0,0,4,0,0] [] [] t1445 = true := by
  decide +kernel
def t1444 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t1444_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,0,4,0,0,0] [] [] t1444 = true := by
  decide +kernel
def t1443 : CertTree := (.dual 10005 [(110,p 0x175d75cb41c5a0c54929089e3882),(74,p 0x175d75cb41c5a0c54929079e3882),(111,p 0x175d75cb41c5a0c54829079e3882),(92,p 0x175d75cb41c5a0c4472906922082),(129,p 0x175d75ca41c520c3c72904922082),(792,p 0x5d75d121071083072944921882),(128,p 0x2ebaa421014a50a1082),(332,p 0x5d729290a1082),(129,p 0x172d4a0a1082),(3609,p 0x5ad6)] [])
theorem t1443_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,4,0,0,0,0] [] [] t1443 = true := by
  decide +kernel
def t1442 : CertTree := (.dual 48 [(2,p 0x175d75d724e61072873906962882),(1,p 0xbaebae99073073945922082),(2,p 0xbaebae89073073944922082),(3,p 0x5d75d144739838e1882),(1,p 0xb96a5111ce70a1082),(15,p 0x5ad6)] [])
theorem t1442_ok : checkTreeNode 12 85 5 [2,0,0,3,4,1,0,0,0,0,0] [] [] t1442 = true := by
  decide +kernel
def t1441 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t1441_ok : checkTreeNode 12 85 5 [2,0,4,3,0,1,0,0,0,0,0] [] [] t1441 = true := by
  decide +kernel
def t1440 : CertTree := (.dual 10003 [(233,p 0x175d75d72ce62641483c618830c2),(465,p 0x175d75d120e61e394824418820c2),(232,p 0x175d75d120e61e314824418820c2),(465,p 0x175d755120e61e314824418820c2),(465,p 0xbaa4a52),(3954,p 0x5ad6)] [])
theorem t1440_ok : checkTreeNode 12 85 5 [2,4,0,3,0,1,0,0,0,0,0] [] [] t1440 = true := by
  decide +kernel
def t1439 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc4472906962882),(1,p 0x2ebaeba641cc3c62905922082),(2,p 0x2ebaeba241cc3c62904922082),(3,p 0x2ebae8a239cc34529038e1882),(1,p 0x172d4a2239ce14a50a1082),(15,p 0x5ad6)] [])
theorem t1439_ok : checkTreeNode 12 85 5 [2,0,0,3,0,1,0,0,0,0,0] [4] [] t1439 = true := by
  decide +kernel
def t361 : CertTree := (.dual 48 [(2,p 0x5d75d75c939889e68a310b),(1,p 0x5d75d74c839879a5883109),(2,p 0x5d75d744839879a4883109),(3,p 0x5d75d14473986963863107),(1,p 0x2e5a9444739c5884205),(15,p 0x16b583)] [])
theorem t361_ok : checkTreeNode 12 85 4 [0,2,0,0,0,1,0,0,0,0,0] [3] [] t361 = true := by
  decide +kernel
def t358 : CertTree := (.branch false t1457 [(1,t1458),(2,t1459),(3,t1460),(4,t1461),(6,t1462),(7,t1463),(9,t1464),(10,t1465)])
theorem t358_ok : checkTreeNode 12 85 4 [2,0,0,0,0,1,0,0,3,0,0] [] [] t358 = true := by
  dsimp only [t358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1457_ok,t1458_ok,t1459_ok,t1460_ok,t1461_ok,t1462_ok,t1463_ok,t1464_ok,t1465_ok]
  decide +kernel
def t357 : CertTree := (.branch false t1448 [(1,t1449),(2,t1450),(3,t1451),(4,t1452),(6,t1453),(8,t1454),(9,t1455),(10,t1456)])
theorem t357_ok : checkTreeNode 12 85 4 [2,0,0,0,0,1,0,3,0,0,0] [] [] t357 = true := by
  dsimp only [t357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1448_ok,t1449_ok,t1450_ok,t1451_ok,t1452_ok,t1453_ok,t1454_ok,t1455_ok,t1456_ok]
  decide +kernel
def t356 : CertTree := (.dual 10005 [(110,p 0x2ebaeb96838b418aa689e3882),(74,p 0x2ebaeb96838b418aa679e3882),(111,p 0x2ebaeb96838b418aa279e3882),(92,p 0x2ebaeb96838b41889e6922082),(129,p 0x2ebaeb94838a41879e4922082),(792,p 0x2ebae89083884187924921882),(128,p 0xbaea90840b10840a1082),(332,p 0xbae525210840a1082),(129,p 0x2e5a9410840a1082),(3609,p 0x5ad6)] [])
theorem t356_ok : checkTreeNode 12 85 4 [2,0,0,0,0,1,3,0,0,0,0] [] [] t356 = true := by
  decide +kernel
def t355 : CertTree := (.dual 9998 [(294,p 0x2ebaebae51cc28e52279a3082),(294,p 0x2ebaebaa49cc24e51e69a3082),(294,p 0x2ebae9a239cc1ce51a38e1882),(294,p 0x2ebae99e39cc1ce51a38e1882),(883,p 0x5d74c842038a1082),(882,p 0x2e5294)] [])
theorem t355_ok : checkTreeNode 12 85 4 [2,0,0,0,3,1,0,0,0,0,0] [] [] t355 = true := by
  decide +kernel
def t354 : CertTree := (.branch false t1439 [(1,t1440),(2,t1441),(4,t1442),(6,t1443),(7,t1444),(8,t1445),(9,t1446),(10,t1447)])
theorem t354_ok : checkTreeNode 12 85 4 [2,0,0,3,0,1,0,0,0,0,0] [] [] t354 = true := by
  dsimp only [t354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1439_ok,t1440_ok,t1441_ok,t1442_ok,t1443_ok,t1444_ok,t1445_ok,t1446_ok,t1447_ok]
  decide +kernel
end Pure12L85
