import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t125269 : CertTree := (.conflictDup 5 8 8 11)
theorem t125269_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,10,2,11,5,4] [] [] t125269 = true := by
  decide +kernel
def t125268 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e2c518828c2)] [])
theorem t125268_ok : checkTreeNode 12 85 12 [1,6,0,3,11,8,10,2,0,5,4] [] [] t125268 = true := by
  decide +kernel
def t125267 : CertTree := (.conflictDup 1 4 5 8)
theorem t125267_ok : checkTreeNode 12 85 12 [1,6,11,3,0,8,10,2,0,5,4] [] [] t125267 = true := by
  decide +kernel
def t125266 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125266_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,10,2,0,5,4] [11] [] t125266 = true := by
  decide +kernel
def t125265 : CertTree := (.conflictDup 4 6 7 10)
theorem t125265_ok : checkTreeNode 12 85 12 [1,6,0,3,10,8,0,2,11,5,4] [] [] t125265 = true := by
  decide +kernel
def t125264 : CertTree := (.conflictDup 3 5 6 8)
theorem t125264_ok : checkTreeNode 12 85 12 [1,6,0,3,10,8,11,2,0,5,4] [] [] t125264 = true := by
  decide +kernel
def t125263 : CertTree := (.conflictDup 0 3 4 6)
theorem t125263_ok : checkTreeNode 12 85 12 [1,6,11,3,10,8,0,2,0,5,4] [] [] t125263 = true := by
  decide +kernel
def t125262 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125262_ok : checkTreeNode 12 85 12 [1,6,0,3,10,8,0,2,0,5,4] [11] [] t125262 = true := by
  decide +kernel
def t88434 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t88434_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,0,2,10,5,4] [] [] t88434 = true := by
  decide +kernel
def t88433 : CertTree := (.branch false t125266 [(2,t125267),(4,t125268),(8,t125269)])
theorem t88433_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,10,2,0,5,4] [] [] t88433 = true := by
  dsimp only [t88433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125266_ok,t125267_ok,t125268_ok,t125269_ok]
  decide +kernel
def t88432 : CertTree := (.branch false t125262 [(2,t125263),(6,t125264),(8,t125265)])
theorem t88432_ok : checkTreeNode 12 85 11 [1,6,0,3,10,8,0,2,0,5,4] [] [] t88432 = true := by
  dsimp only [t88432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125262_ok,t125263_ok,t125264_ok,t125265_ok]
  decide +kernel
def t88431 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t88431_ok : checkTreeNode 12 85 11 [1,6,10,3,0,8,0,2,0,5,4] [] [] t88431 = true := by
  decide +kernel
def t88430 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88430_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,0,2,0,5,4] [10] [] t88430 = true := by
  decide +kernel
def t52524 : CertTree := (.branch false t88430 [(2,t88431),(4,t88432),(6,t88433),(8,t88434)])
theorem t52524_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,0,2,0,5,4] [] [] t52524 = true := by
  dsimp only [t52524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88430_ok,t88431_ok,t88432_ok,t88433_ok,t88434_ok]
  decide +kernel
def t27700 : CertTree := (.dual 10003 [(357,p 0x2e9a231482c418820c2),(1072,p 0x2689e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t27700_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,2,8,5,4] [] [] t27700 = true := by
  decide +kernel
def t27699 : CertTree := (.dual 9997 [(588,p 0xb96940b49c9a2414834518828c2),(588,p 0xb96940949c89a31482c418820c2),(589,p 0x318c)] [])
theorem t27699_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,8,2,0,5,4] [] [] t27699 = true := by
  decide +kernel
def t27698 : CertTree := (.advance 9 11 t52524)
theorem t27698_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,0,2,0,5,4] [] [] t27698 = true := by
  dsimp only [t27698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52524_ok]
  decide +kernel
def t27697 : CertTree := (.dual 5000 [(341,p 0xb9694174c8314418834518828c2),(227,p 0xb96941144631431882c418820c2),(114,p 0x4c94a0318c)] [])
theorem t27697_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,0,2,0,5,4] [] [] t27697 = true := by
  decide +kernel
def t27696 : CertTree := (.dual 10003 [(1429,p 0x2e5a504d13c62902946),(1428,p 0x79a294a)] [])
theorem t27696_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,0,2,0,5,4] [] [] t27696 = true := by
  decide +kernel
def t27695 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27695_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,2,0,5,4] [8] [] t27695 = true := by
  decide +kernel
def t13950 : CertTree := (.branch false t27695 [(2,t27696),(4,t27697),(5,t27698),(6,t27699),(8,t27700)])
theorem t13950_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,0,2,0,5,4] [] [] t13950 = true := by
  dsimp only [t13950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27695_ok,t27696_ok,t27697_ok,t27698_ok,t27699_ok,t27700_ok]
  decide +kernel
def t6336 : CertTree := (.dual 48 [(2,p 0x5d34472906962882),(1,p 0x4d13c62905922082),(2,p 0x4513c62904922082),(3,p 0x44f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6336_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,2,6,5,4] [] [] t6336 = true := by
  decide +kernel
def t6335 : CertTree := (.dual 10005 [(280,p 0x172d281693974482907962882),(124,p 0x172d281693954472905962882),(403,p 0x172d281693934472905962882),(125,p 0x172d281693934472905922082),(93,p 0x34529438a1082),(1211,p 0x38a1082),(93,p 0xa1082)] [])
theorem t6335_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,2,0,5,4] [] [] t6335 = true := by
  decide +kernel
def t6334 : CertTree := (.dual 33 [(2,p 0x172d282e49cc4482906962882),(1,p 0x172d282641cc3462905922082),(1,p 0x172d282241cc3462904922082)] [])
theorem t6334_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,2,0,5,4] [] [] t6334 = true := by
  decide +kernel
def t6333 : CertTree := (.conflictDup 3 5 9 11)
theorem t6333_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,2,0,5,4] [] [] t6333 = true := by
  decide +kernel
def t6332 : CertTree := (.conflictDup 2 4 9 11)
theorem t6332_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,2,0,5,4] [] [] t6332 = true := by
  decide +kernel
def t6331 : CertTree := (.advance 0 2 t13950)
theorem t6331_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,2,0,5,4] [] [] t6331 = true := by
  dsimp only [t6331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13950_ok]
  decide +kernel
def t6330 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t6330_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,2,0,5,4] [6] [] t6330 = true := by
  decide +kernel
def t2480 : CertTree := (.dual 10002 [(152,p 0x175d33cd1883122082),(454,p 0x175513cd1883122082),(152,p 0x175513cb1483122082),(757,p 0x1544f3cb14830e1882),(606,p 0x113cf34910830e1882)] [])
theorem t2480_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,2,5,4] [] [] t2480 = true := by
  decide +kernel
def t2479 : CertTree := (.dual 10002 [(121,p 0x5cb5245a905d54cd1883162882),(1243,p 0x5cb5245a904d13cd1483122082),(91,p 0x172d4916a4113cd10840e1882),(212,p 0x2e529244f18a50e1882),(91,p 0x2e529244d18a50e1882)] [])
theorem t2479_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,5,2,0,4] [] [] t2479 = true := by
  decide +kernel
def t2478 : CertTree := (.dual 10000 [(377,p 0x5cb524b96839544f1c83162882),(472,p 0x5cb524a92838f3cb1483122082),(94,p 0x5cb524a92838f3cb14830e1882),(378,p 0x5cb524992838f3cb10830e1882),(566,p 0x172d4912840f34910830e1882)] [])
theorem t2478_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,0,2,0,4] [] [] t2478 = true := by
  decide +kernel
def t2477 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t2477_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,0,2,0,4] [] [] t2477 = true := by
  decide +kernel
def t2476 : CertTree := (.dual 20 [(1,p 0x5cb524baa990628d1883162882),(1,p 0x5cb524aa678e628b14830e1882),(1,p 0x5cb5249a278e628b10830e1882),(1,p 0x5cb52499e78c628b10830e1882)] [])
theorem t2476_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,0,2,0,4] [] [] t2476 = true := by
  decide +kernel
def t2475 : CertTree := (.dual 10002 [(140,p 0x5cb524baa99e39481ca3162882),(1224,p 0x5cb524ba689e314814a3122082),(174,p 0x5cb52489e79a314814a3122082),(245,p 0x2e5a923cf14a50a1082)] [])
theorem t2475_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,0,2,0,4] [] [] t2475 = true := by
  decide +kernel
def t2474 : CertTree := (.dual 10002 [(980,p 0x5cb524ba689e68a41842082102),(196,p 0x5cb524aa679e58a41842082102),(99,p 0x5cb5249a679e58a41842082102),(196,p 0x172d492699e6922106),(490,p 0x172d492679a6922106),(1274,p 0x79a294a),(98,p 0x1e318c)] [])
theorem t2474_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,0,2,0,4] [] [] t2474 = true := by
  decide +kernel
def t2473 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t2473_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,2,0,4] [5] [] t2473 = true := by
  decide +kernel
def t2357 : CertTree := (.branch false t6330 [(1,t6331),(2,t6332),(4,t6333),(5,t6334),(6,t6335),(8,t6336)])
theorem t2357_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,2,0,5,4] [] [] t2357 = true := by
  dsimp only [t2357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6330_ok,t6331_ok,t6332_ok,t6333_ok,t6334_ok,t6335_ok,t6336_ok]
  decide +kernel
def t2356 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t2356_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,2,5,0,4] [] [] t2356 = true := by
  decide +kernel
def t2355 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t2355_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,2,0,0,4] [] [] t2355 = true := by
  decide +kernel
def t2354 : CertTree := (.dual 10004 [(385,p 0x5d72d282e59cc44829069a3082),(769,p 0x5d72d282641cc3c62905922082),(769,p 0x294a0a1082)] [])
theorem t2354_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,2,0,0,4] [] [] t2354 = true := by
  decide +kernel
def t2353 : CertTree := (.dual 9999 [(709,p 0x5d72d282e99062873106962882),(36,p 0x5d72d282689062873106962882),(283,p 0x5d72d282688e62863105962882),(213,p 0xb92948f18c60a1082),(461,p 0x2e4a5218c60a1082),(213,p 0x5a9418c60a1082)] [])
theorem t2353_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,2,0,0,4] [] [] t2353 = true := by
  decide +kernel
def t2352 : CertTree := (.dual 10001 [(263,p 0x5d72d282e9a2394818a3162882),(1053,p 0x5d72d282689e314814a3122082),(789,p 0x5a943cd14a50a1082)] [])
theorem t2352_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,2,0,0,4] [] [] t2352 = true := by
  decide +kernel
def t2351 : CertTree := (.dual 9997 [(588,p 0x5d72d282e9a2414834518828c2),(588,p 0x5d72d282689a31482c418820c2),(589,p 0xa528318c),(1176,p 0x5294)] [])
theorem t2351_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,2,0,0,4] [] [] t2351 = true := by
  decide +kernel
def t2350 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t2350_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,2,0,0,4] [5] [] t2350 = true := by
  decide +kernel
def t746 : CertTree := (.branch false t2473 [(1,t2474),(3,t2475),(4,t2476),(5,t2477),(6,t2478),(7,t2479),(9,t2480)])
theorem t746_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,2,0,4] [] [] t746 = true := by
  dsimp only [t746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2473_ok,t2474_ok,t2475_ok,t2476_ok,t2477_ok,t2478_ok,t2479_ok,t2480_ok]
  decide +kernel
def t745 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t745_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,2,4,0] [] [] t745 = true := by
  decide +kernel
def t744 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905d344d1483122082),(1072,p 0x175cb5245a904d13cd1483122082),(357,p 0xb94a50d18a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t744_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,4,2,0,0] [] [] t744 = true := by
  decide +kernel
def t743 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t743_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,4,0,2,0,0] [] [] t743 = true := by
  decide +kernel
def t742 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t742_ok : checkTreeNode 12 85 5 [1,0,3,0,0,4,0,0,2,0,0] [] [] t742 = true := by
  decide +kernel
def t741 : CertTree := (.dual 400 [(18,p 0x175cb524baa990628d1883162882),(2,p 0x175cb524ba688e628d1883162882),(1,p 0x175cb524aa678e628b1483162882),(2,p 0x175cb524aa678e628b1483122082),(27,p 0x175cb524aa678e628b14830e1882),(24,p 0x175cb52499e78e628b10830e1882),(4,p 0x2eb96a4933cd18c50e1882)] [])
theorem t741_ok : checkTreeNode 12 85 5 [1,0,3,0,4,0,0,0,2,0,0] [] [] t741 = true := by
  decide +kernel
def t740 : CertTree := (.dual 10000 [(526,p 0x175cb524baa99e394814a3122082),(790,p 0x175cb524ba679e394814a3122082),(131,p 0xbae5a925513cd18a4122082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t740_ok : checkTreeNode 12 85 5 [1,0,3,4,0,0,0,0,2,0,0] [] [] t740 = true := by
  decide +kernel
def t739 : CertTree := (.dual 10003 [(311,p 0x175cb524bae9a278c41852082902),(75,p 0x175cb524baa89e68a41842082102),(634,p 0x175cb524ba689e68a41842082102),(75,p 0x175cb524ba679e58a41842082102),(37,p 0x175cb5249a679e58a41842082102),(74,p 0x5d72d492699e7962906),(249,p 0x5d72d492679e7922106),(75,p 0x5d72d492679e6922106),(174,p 0x175cb52479e314a),(75,p 0x175cb52479a314a),(3221,p 0x5ad6)] [])
theorem t739_ok : checkTreeNode 12 85 5 [1,4,3,0,0,0,0,0,2,0,0] [] [] t739 = true := by
  decide +kernel
def t738 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f1883162882),(1,p 0x2eb96a4974d13cd1483122082),(2,p 0x2eb96a4974513cd1083122082),(3,p 0xbae5a924513cd14840e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t738_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,2,0,0] [4] [] t738 = true := by
  decide +kernel
def t700 : CertTree := (.branch false t2350 [(1,t2351),(2,t2352),(4,t2353),(5,t2354),(6,t2355),(8,t2356),(9,t2357)])
theorem t700_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,2,0,0,4] [] [] t700 = true := by
  dsimp only [t700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2350_ok,t2351_ok,t2352_ok,t2353_ok,t2354_ok,t2355_ok,t2356_ok,t2357_ok]
  decide +kernel
def t699 : CertTree := (.dual 9998 [(588,p 0x172d6a2e5a505d34482906962882),(588,p 0x172d6a2e5a504d13462905922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t699_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,2,0,4,0] [] [] t699 = true := by
  decide +kernel
def t698 : CertTree := (.dual 10000 [(526,p 0x175cb5245a905533c72905922082),(790,p 0x175cb5245a904cf3c72905922082),(131,p 0x175cb524529044f3462904922082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t698_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,2,4,0,0] [] [] t698 = true := by
  decide +kernel
def t697 : CertTree := (.dual 25 [(1,p 0x175d72d2816939544829069a2882),(2,p 0x175d72d281293913c62905922082),(2,p 0x17294a0a1082)] [])
theorem t697_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,4,2,0,0,0] [] [] t697 = true := by
  decide +kernel
def t696 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t696_ok : checkTreeNode 12 85 5 [1,0,0,3,0,4,0,2,0,0,0] [] [] t696 = true := by
  decide +kernel
def t695 : CertTree := (.dual 25 [(1,p 0x175d72d282ea90628831069a2882),(2,p 0x175d72d282688e62863105922082),(2,p 0x17294a0a1082)] [])
theorem t695_ok : checkTreeNode 12 85 5 [1,0,0,3,4,0,0,2,0,0,0] [] [] t695 = true := by
  decide +kernel
def t694 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414818a31a2882),(2,p 0x175d72d282689e314814a3122082),(2,p 0x17294a0a1082)] [])
theorem t694_ok : checkTreeNode 12 85 5 [1,0,4,3,0,0,0,2,0,0,0] [] [] t694 = true := by
  decide +kernel
def t693 : CertTree := (.dual 25 [(1,p 0x175d72d282eaa2414834618828c2),(2,p 0x175d72d282689e31482c418820c2),(2,p 0x2e5294)] [])
theorem t693_ok : checkTreeNode 12 85 5 [1,4,0,3,0,0,0,2,0,0,0] [] [] t693 = true := by
  decide +kernel
def t692 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d34472906962882),(1,p 0x2ebae5a504d13c62905922082),(2,p 0x2ebae5a504513c62904922082),(3,p 0xbae5a5244f34529038e1882),(1,p 0x2e5a943cd14a50a1082),(15,p 0x5ad6)] [])
theorem t692_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,2,0,0,0] [4] [] t692 = true := by
  decide +kernel
def t132 : CertTree := (.branch false t738 [(1,t739),(3,t740),(4,t741),(5,t742),(6,t743),(7,t744),(9,t745),(10,t746)])
theorem t132_ok : checkTreeNode 12 85 4 [1,0,3,0,0,0,0,0,2,0,0] [] [] t132 = true := by
  dsimp only [t132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t738_ok,t739_ok,t740_ok,t741_ok,t742_ok,t743_ok,t744_ok,t745_ok,t746_ok]
  decide +kernel
def t130 : CertTree := (.dual 48 [(2,p 0x5d72d492eba689e6962882),(1,p 0x5d72d492e9a279a5922082),(2,p 0x5d72d492e8a279a4922082),(3,p 0x5d72d492289e69638e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t130_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,0,2,0,0] [3] [] t130 = true := by
  decide +kernel
def t127 : CertTree := (.dual 10003 [(357,p 0x2eb96a48b520ba689a5922082),(1072,p 0x2eb96a48b5209a279a5922082),(357,p 0xb94a50d18a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t127_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,0,2,3,0,0] [] [] t127 = true := by
  decide +kernel
def t126 : CertTree := (.dual 9998 [(526,p 0x2ebae5a502d272689e6962882),(181,p 0x2ebae5a502d27268965962882),(115,p 0x2ebae5a502d27268965922082),(181,p 0x2ebae5a502d27228965922082),(148,p 0x5d725292259248e1882),(148,p 0x172d4a2259238e1882),(543,p 0x2e5a9434b10840a1082),(148,p 0xb96a50d14a50a1082)] [])
theorem t126_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,3,2,0,0,0] [] [] t126 = true := by
  decide +kernel
def t123 : CertTree := (.branch false t692 [(1,t693),(2,t694),(4,t695),(5,t696),(6,t697),(8,t698),(9,t699),(10,t700)])
theorem t123_ok : checkTreeNode 12 85 4 [1,0,0,3,0,0,0,2,0,0,0] [] [] t123 = true := by
  dsimp only [t123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t692_ok,t693_ok,t694_ok,t695_ok,t696_ok,t697_ok,t698_ok,t699_ok,t700_ok]
  decide +kernel
end Pure12L85
