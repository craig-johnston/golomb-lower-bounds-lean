import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t78348 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t78348_ok : checkTreeNode 12 85 10 [4,8,3,0,1,0,6,0,9,5,2] [] [] t78348 = true := by
  decide +kernel
def t78347 : CertTree := (.conflictDup 0 3 6 8)
theorem t78347_ok : checkTreeNode 12 85 10 [4,8,3,0,1,0,6,9,0,5,2] [] [] t78347 = true := by
  decide +kernel
def t78346 : CertTree := (.conflictDup 0 3 5 7)
theorem t78346_ok : checkTreeNode 12 85 10 [4,8,3,0,1,9,6,0,0,5,2] [] [] t78346 = true := by
  decide +kernel
def t78345 : CertTree := (.conflictDup 0 2 2 4)
theorem t78345_ok : checkTreeNode 12 85 10 [4,8,3,9,1,0,6,0,0,5,2] [] [] t78345 = true := by
  decide +kernel
def t78344 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78344_ok : checkTreeNode 12 85 10 [4,8,3,0,1,0,6,0,0,5,2] [9] [] t78344 = true := by
  decide +kernel
def t42565 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42565_ok : checkTreeNode 12 85 9 [4,0,3,0,1,0,6,0,8,5,2] [] [] t42565 = true := by
  decide +kernel
def t42564 : CertTree := (.dual 16 [(1,p 0xb96940b49c890628f1883162882),(1,p 0xb96940949c890628d14830e1882)] [])
theorem t42564_ok : checkTreeNode 12 85 9 [4,0,3,0,1,0,6,8,0,5,2] [] [] t42564 = true := by
  decide +kernel
def t42563 : CertTree := (.dual 10004 [(103,p 0xbae5a0e2d0610828f1c831a3082),(412,p 0xbae5a0e2d0610828f1c831a2882),(104,p 0xbae5a0e250610828f1c831a2882),(927,p 0x2e890838910830e1882),(310,p 0x84201884)] [])
theorem t42563_ok : checkTreeNode 12 85 9 [4,0,3,0,1,8,6,0,0,5,2] [] [] t42563 = true := by
  decide +kernel
def t42562 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42562_ok : checkTreeNode 12 85 9 [4,0,3,8,1,0,6,0,0,5,2] [] [] t42562 = true := by
  decide +kernel
def t42561 : CertTree := (.branch false t78344 [(3,t78345),(5,t78346),(7,t78347),(8,t78348)])
theorem t42561_ok : checkTreeNode 12 85 9 [4,8,3,0,1,0,6,0,0,5,2] [] [] t42561 = true := by
  dsimp only [t42561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78344_ok,t78345_ok,t78346_ok,t78347_ok,t78348_ok]
  decide +kernel
def t42560 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42560_ok : checkTreeNode 12 85 9 [4,0,3,0,1,0,6,0,0,5,2] [8] [] t42560 = true := by
  decide +kernel
def t21338 : CertTree := (.conflictDup 0 2 9 11)
theorem t21338_ok : checkTreeNode 12 85 8 [4,5,0,0,1,0,6,0,3,7,2] [] [] t21338 = true := by
  decide +kernel
def t21337 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t21337_ok : checkTreeNode 12 85 8 [4,5,0,0,1,0,6,7,3,0,2] [] [] t21337 = true := by
  decide +kernel
def t21336 : CertTree := (.dual 10003 [(388,p 0x172d492e5a0e2d061682933c718838c2),(33,p 0x172d492e5a0e25061282913c718838c2),(129,p 0xb96a491210710830b1c318818c2),(971,p 0x5cb524890838b1c318818c2),(129,p 0xb528890838b1c318818c2)] [])
theorem t21336_ok : checkTreeNode 12 85 8 [4,5,0,0,1,7,6,0,3,0,2] [] [] t21336 = true := by
  decide +kernel
def t21335 : CertTree := (.dual 10003 [(577,p 0x172d492e5a0e4c8314398834518828c2),(449,p 0x172d492e4a0e3c731439882c518828c2),(192,p 0x5cb5244a1034631418c6),(577,p 0x2e529221081a318a),(192,p 0x5294)] [])
theorem t21335_ok : checkTreeNode 12 85 8 [4,5,0,7,1,0,6,0,3,0,2] [] [] t21335 = true := by
  decide +kernel
def t21334 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t21334_ok : checkTreeNode 12 85 8 [4,5,7,0,1,0,6,0,3,0,2] [] [] t21334 = true := by
  decide +kernel
def t21333 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21333_ok : checkTreeNode 12 85 8 [4,5,0,0,1,0,6,0,3,0,2] [7] [] t21333 = true := by
  decide +kernel
def t21332 : CertTree := (.branch false t42560 [(1,t42561),(3,t42562),(5,t42563),(7,t42564),(8,t42565)])
theorem t21332_ok : checkTreeNode 12 85 8 [4,0,3,0,1,0,6,0,0,5,2] [] [] t21332 = true := by
  dsimp only [t21332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42560_ok,t42561_ok,t42562_ok,t42563_ok,t42564_ok,t42565_ok]
  decide +kernel
def t10251 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t10251_ok : checkTreeNode 12 85 7 [2,0,3,0,0,1,0,0,6,5,4] [] [] t10251 = true := by
  decide +kernel
def t10250 : CertTree := (.dual 20 [(2,p 0x172d282241cc44d1883122082),(1,p 0x1729282241cc34910830e1882),(1,p 0x1525282241cc34910830e1882)] [])
theorem t10250_ok : checkTreeNode 12 85 7 [2,0,3,0,0,1,0,6,0,5,4] [] [] t10250 = true := by
  decide +kernel
def t10249 : CertTree := (.dual 16 [(1,p 0x175cb41c520c44f1c83162882),(1,p 0xba2420e34910830e1882),(1,p 0xaa2420e34910830e1882)] [])
theorem t10249_ok : checkTreeNode 12 85 7 [2,0,3,0,0,1,6,0,0,5,4] [] [] t10249 = true := by
  decide +kernel
def t10248 : CertTree := (.dual 10000 [(432,p 0x175d72ce612728f1c831a3082),(494,p 0x175d120e60e728d1883121882),(185,p 0xba678e730910830e1882),(62,p 0xaa278e730910830e1882),(555,p 0x4d11ce70e1882)] [])
theorem t10248_ok : checkTreeNode 12 85 7 [2,0,3,0,6,1,0,0,0,5,4] [] [] t10248 = true := by
  decide +kernel
def t10247 : CertTree := (.conflictDup 2 4 9 11)
theorem t10247_ok : checkTreeNode 12 85 7 [2,0,3,6,0,1,0,0,0,5,4] [] [] t10247 = true := by
  decide +kernel
def t10246 : CertTree := (.conflictDup 1 3 9 11)
theorem t10246_ok : checkTreeNode 12 85 7 [2,6,3,0,0,1,0,0,0,5,4] [] [] t10246 = true := by
  decide +kernel
def t10245 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10245_ok : checkTreeNode 12 85 7 [2,0,3,0,0,1,0,0,0,5,4] [6] [] t10245 = true := by
  decide +kernel
def t10220 : CertTree := (.conflictDup 0 2 8 10)
theorem t10220_ok : checkTreeNode 12 85 7 [4,5,0,0,1,0,0,0,3,6,2] [] [] t10220 = true := by
  decide +kernel
def t10219 : CertTree := (.conflictDup 0 2 7 9)
theorem t10219_ok : checkTreeNode 12 85 7 [4,5,0,0,1,0,0,6,3,0,2] [] [] t10219 = true := by
  decide +kernel
def t10218 : CertTree := (.branch false t21333 [(2,t21334),(3,t21335),(5,t21336),(7,t21337),(9,t21338)])
theorem t10218_ok : checkTreeNode 12 85 7 [4,5,0,0,1,0,6,0,3,0,2] [] [] t10218 = true := by
  dsimp only [t10218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21333_ok,t21334_ok,t21335_ok,t21336_ok,t21337_ok,t21338_ok]
  decide +kernel
def t10217 : CertTree := (.dual 10003 [(536,p 0x2e5a925d724e612728f34618830c2),(357,p 0x2e5a925d11ce60e728d1c318818c2),(178,p 0x2e5a924cf1ce60e728d1c318818c2),(358,p 0x2e5a924cf1ce60e728b1c318818c2),(178,p 0x172d492678e730b1c318818c2),(179,p 0x2e5a924c739c58e18c4)] [])
theorem t10217_ok : checkTreeNode 12 85 7 [4,5,0,0,1,6,0,0,3,0,2] [] [] t10217 = true := by
  decide +kernel
def t10216 : CertTree := (.dual 10000 [(179,p 0x2e5a925d74c8314418834618828c2),(892,p 0x2e5a925d344731439882c518828c2),(1608,p 0xb52889e318c)] [])
theorem t10216_ok : checkTreeNode 12 85 7 [4,5,0,6,1,0,0,0,3,0,2] [] [] t10216 = true := by
  decide +kernel
def t10215 : CertTree := (.dual 10000 [(698,p 0x2e5a925d344831468a41852082902),(232,p 0x172d492a99e398a2c520c2904),(930,p 0x2e5a924d13c73142908),(233,p 0x2e5a924cf3463142908)] [])
theorem t10215_ok : checkTreeNode 12 85 7 [4,5,6,0,1,0,0,0,3,0,2] [] [] t10215 = true := by
  decide +kernel
def t10214 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10214_ok : checkTreeNode 12 85 7 [4,5,0,0,1,0,0,0,3,0,2] [6] [] t10214 = true := by
  decide +kernel
def t10213 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t10213_ok : checkTreeNode 12 85 7 [4,0,3,0,1,0,0,0,6,5,2] [] [] t10213 = true := by
  decide +kernel
def t10212 : CertTree := (.dual 10003 [(526,p 0x172d282e990628d1883162882),(527,p 0x172d282a890628d1883162082),(526,p 0x4a523cd18c50e1882)] [])
theorem t10212_ok : checkTreeNode 12 85 7 [4,0,3,0,1,0,0,6,0,5,2] [] [] t10212 = true := by
  decide +kernel
def t10211 : CertTree := (.advance 9 11 t21332)
theorem t10211_ok : checkTreeNode 12 85 7 [4,0,3,0,1,0,6,0,0,5,2] [] [] t10211 = true := by
  dsimp only [t10211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21332_ok]
  decide +kernel
def t10210 : CertTree := (.conflictDup 4 6 9 11)
theorem t10210_ok : checkTreeNode 12 85 7 [4,0,3,0,1,6,0,0,0,5,2] [] [] t10210 = true := by
  decide +kernel
def t10209 : CertTree := (.conflictDup 3 5 9 11)
theorem t10209_ok : checkTreeNode 12 85 7 [4,0,3,6,1,0,0,0,0,5,2] [] [] t10209 = true := by
  decide +kernel
def t10208 : CertTree := (.dual 10004 [(556,p 0x175d544831468c41852082902),(555,p 0x5d544f1cc5162906),(556,p 0x5d344f1cc5162906),(555,p 0x9a279a318a),(556,p 0x2239ce)] [])
theorem t10208_ok : checkTreeNode 12 85 7 [4,6,3,0,1,0,0,0,0,5,2] [] [] t10208 = true := by
  decide +kernel
def t10207 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t10207_ok : checkTreeNode 12 85 7 [4,0,3,0,1,0,0,0,0,5,2] [6] [] t10207 = true := by
  decide +kernel
def t4145 : CertTree := (.branch false t10245 [(1,t10246),(3,t10247),(4,t10248),(6,t10249),(7,t10250),(8,t10251)])
theorem t4145_ok : checkTreeNode 12 85 6 [2,0,3,0,0,1,0,0,0,5,4] [] [] t4145 = true := by
  dsimp only [t4145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10245_ok,t10246_ok,t10247_ok,t10248_ok,t10249_ok,t10250_ok,t10251_ok]
  decide +kernel
def t4144 : CertTree := (.dual 10006 [(26,p 0x5cb524bae59cc5cf1c831e3082),(25,p 0x5cb524bae59cc4cf1c831e3082),(26,p 0x5cb524bae59cc4cf1c831a3082),(969,p 0x5cb524ba649cc3cd1883122082),(281,p 0x5cb52499e39cc3c910830e1882),(280,p 0x5cb52489e39cc34910830e1882),(281,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4144_ok : checkTreeNode 12 85 6 [2,0,3,0,0,1,0,0,5,0,4] [] [] t4144 = true := by
  decide +kernel
def t4143 : CertTree := (.dual 10002 [(172,p 0x5d72d282649cc44d1883122082),(690,p 0x5d72d282641cc44d1883122082),(345,p 0x5d72d282241cc3cb1483122082),(517,p 0x5d525282241cc34910830e1882),(173,p 0x2e4a5218a50e1882)] [])
theorem t4143_ok : checkTreeNode 12 85 6 [2,0,3,0,0,1,0,5,0,0,4] [] [] t4143 = true := by
  decide +kernel
def t4142 : CertTree := (.dual 10000 [(588,p 0x5d75cb41c5a0c44f1c831a2882),(588,p 0x2eba2420e34910830e1882),(589,p 0x2eaa2420e34910830e1882)] [])
theorem t4142_ok : checkTreeNode 12 85 6 [2,0,3,0,0,1,5,0,0,0,4] [] [] t4142 = true := by
  decide +kernel
def t4141 : CertTree := (.dual 10000 [(116,p 0x5d75d724e612728f1c831a3082),(349,p 0x5d75d320e610728d1883161882),(465,p 0x5d75d120e610728d18830e1882),(465,p 0x5d74d11ce60e728d14830e1882),(233,p 0x175d33c739839ca14840e1882),(698,p 0x174d11ce70e1082)] [])
theorem t4141_ok : checkTreeNode 12 85 6 [2,0,3,0,5,1,0,0,0,0,4] [] [] t4141 = true := by
  decide +kernel
def t4140 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t4140_ok : checkTreeNode 12 85 6 [2,0,3,5,0,1,0,0,0,0,4] [] [] t4140 = true := by
  decide +kernel
def t4139 : CertTree := (.dual 10002 [(1053,p 0x5d75d320e61e68a41842082102),(131,p 0x175534473986922106),(132,p 0x174d34473986922106),(263,p 0x174d33c73986922106),(789,p 0x174d13c73986922106),(395,p 0x174d13c7398314a),(132,p 0x154c8420314a)] [])
theorem t4139_ok : checkTreeNode 12 85 6 [2,5,3,0,0,1,0,0,0,0,4] [] [] t4139 = true := by
  decide +kernel
def t4138 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4138_ok : checkTreeNode 12 85 6 [2,0,3,0,0,1,0,0,0,0,4] [5] [] t4138 = true := by
  decide +kernel
def t4134 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t4134_ok : checkTreeNode 12 85 6 [4,0,0,0,1,0,0,0,3,5,2] [] [] t4134 = true := by
  decide +kernel
def t4133 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t4133_ok : checkTreeNode 12 85 6 [4,0,0,0,1,0,0,5,3,0,2] [] [] t4133 = true := by
  decide +kernel
def t4132 : CertTree := (.dual 10000 [(128,p 0x5cb524b96839324c51e6962882),(577,p 0x5cb524b96839120c51e5962882),(641,p 0x5cb524990838f1cc51648e1882),(257,p 0x5cb524990838f1cc51638e1882),(192,p 0xb96a48d18c51638a1082)] [])
theorem t4132_ok : checkTreeNode 12 85 6 [4,0,0,0,1,0,5,0,3,0,2] [] [] t4132 = true := by
  decide +kernel
def t4131 : CertTree := (.dual 10000 [(465,p 0x5cb524baa49cc24e51e69a3082),(233,p 0x5cb524ba639cc1ce51a58e1882),(232,p 0x5cb524ba639cc1ce51a38e1882),(233,p 0x5cb524a9e39cc1ce51a38e1882),(77,p 0x5cb52499e39cc1ce51a38e1882),(504,p 0x5cb52499e39cc1ce51638e1882),(78,p 0xb96a4931ce71638a1082),(38,p 0x2e5a924c739c38a1082)] [])
theorem t4131_ok : checkTreeNode 12 85 6 [4,0,0,0,1,5,0,0,3,0,2] [] [] t4131 = true := by
  decide +kernel
def t4130 : CertTree := (.dual 10002 [(531,p 0x5cb524bae99062873106962882),(439,p 0x5cb524ba688e62873106962882),(151,p 0x5cb524a9e68c628631048a1082),(19,p 0x172d492679a318a18c40a1082),(15,p 0x1729492679a318a18c40a1082),(19,p 0x1729492279a318a18c40a1082),(351,p 0x2e529244f18c60a1082),(195,p 0x5a9444f18c60a1082),(20,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t4130_ok : checkTreeNode 12 85 6 [4,0,0,5,1,0,0,0,3,0,2] [] [] t4130 = true := by
  decide +kernel
def t4129 : CertTree := (.dual 80 [(4,p 0x5cb524baa990628d1883162882),(1,p 0x5cb524ba678e628b14830e1882),(1,p 0x5cb524aa678e628b14830e1882),(1,p 0x5cb524aa278e628b14830e1882),(7,p 0x5cb5249a278e628b14830e1882),(2,p 0xb96a4933cd18c50e1882)] [])
theorem t4129_ok : checkTreeNode 12 85 6 [4,0,5,0,1,0,0,0,3,0,2] [] [] t4129 = true := by
  decide +kernel
def t4128 : CertTree := (.branch false t10214 [(2,t10215),(3,t10216),(5,t10217),(6,t10218),(7,t10219),(9,t10220)])
theorem t4128_ok : checkTreeNode 12 85 6 [4,5,0,0,1,0,0,0,3,0,2] [] [] t4128 = true := by
  dsimp only [t4128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10214_ok,t10215_ok,t10216_ok,t10217_ok,t10218_ok,t10219_ok,t10220_ok]
  decide +kernel
def t4127 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4127_ok : checkTreeNode 12 85 6 [4,0,0,0,1,0,0,0,3,0,2] [5] [] t4127 = true := by
  decide +kernel
def t4126 : CertTree := (.branch false t10207 [(1,t10208),(3,t10209),(5,t10210),(6,t10211),(7,t10212),(8,t10213)])
theorem t4126_ok : checkTreeNode 12 85 6 [4,0,3,0,1,0,0,0,0,5,2] [] [] t4126 = true := by
  dsimp only [t4126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10207_ok,t10208_ok,t10209_ok,t10210_ok,t10211_ok,t10212_ok,t10213_ok]
  decide +kernel
def t4125 : CertTree := (.dual 16 [(1,p 0x5cb524bae990628d1883162882),(1,p 0x5cb5249a278e628b14830e1882),(1,p 0x5cb52499e78c628910830e1882)] [])
theorem t4125_ok : checkTreeNode 12 85 6 [4,0,3,0,1,0,0,0,5,0,2] [] [] t4125 = true := by
  decide +kernel
def t4124 : CertTree := (.dual 10002 [(278,p 0x5d72d282e890628d1883162882),(278,p 0x5d72d2826890628d1883162882),(277,p 0x5d72d2826890628b1483162882),(556,p 0x5d72d2822890628b14830e1882),(278,p 0x2e4a523cd18c50e1882)] [])
theorem t4124_ok : checkTreeNode 12 85 6 [4,0,3,0,1,0,0,5,0,0,2] [] [] t4124 = true := by
  decide +kernel
def t4123 : CertTree := (.dual 10001 [(189,p 0x5d75cb41c990628f1883162882),(377,p 0x5d75cb41c990628d1883162882),(1038,p 0x5d74c841c78e628b14830e1882),(188,p 0xba6890838f18c50e1882),(283,p 0x16a5084201884)] [])
theorem t4123_ok : checkTreeNode 12 85 6 [4,0,3,0,1,0,5,0,0,0,2] [] [] t4123 = true := by
  decide +kernel
def t4122 : CertTree := (.dual 10000 [(116,p 0x5d75d724e612728f1c831a3082),(349,p 0x5d75d320e610728d1883161882),(465,p 0x5d75d120e610728d18830e1882),(465,p 0x5d74d11ce60e728d14830e1882),(233,p 0x175d33c739839ca14840e1882),(698,p 0x174d11ce70e1082)] [])
theorem t4122_ok : checkTreeNode 12 85 6 [4,0,3,0,1,5,0,0,0,0,2] [] [] t4122 = true := by
  decide +kernel
def t4121 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t4121_ok : checkTreeNode 12 85 6 [4,0,3,5,1,0,0,0,0,0,2] [] [] t4121 = true := by
  decide +kernel
def t4120 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t4120_ok : checkTreeNode 12 85 6 [4,5,3,0,1,0,0,0,0,0,2] [] [] t4120 = true := by
  decide +kernel
def t4119 : CertTree := (.dual 48 [(2,p 0xbaebae990628f1883162882),(1,p 0xbaeba688e628d1483122082),(2,p 0xbaeba288e628d1083122082),(3,p 0x2eba289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t4119_ok : checkTreeNode 12 85 6 [4,0,3,0,1,0,0,0,0,0,2] [5] [] t4119 = true := by
  decide +kernel
def t1438 : CertTree := (.branch false t4138 [(1,t4139),(3,t4140),(4,t4141),(6,t4142),(7,t4143),(8,t4144),(9,t4145)])
theorem t1438_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,0,0,0,0,4] [] [] t1438 = true := by
  dsimp only [t1438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4138_ok,t4139_ok,t4140_ok,t4141_ok,t4142_ok,t4143_ok,t4144_ok,t4145_ok]
  decide +kernel
def t1437 : CertTree := (.dual 10000 [(172,p 0x172d6a2ebae51cc44f1c831a3082),(690,p 0x172d6a2eba641cc44d1883122082),(517,p 0x172d6a2e9a239cc34910830e1882),(173,p 0x172d6a2e8a239cc34910830e1882),(172,p 0x172d6a2a8a239cc34910830e1882),(173,p 0x172d6a2a89e39cc34910830e1882)] [])
theorem t1437_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,0,0,0,4,0] [] [] t1437 = true := by
  decide +kernel
def t1436 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t1436_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,0,0,4,0,0] [] [] t1436 = true := by
  decide +kernel
def t1435 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t1435_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,0,4,0,0,0] [] [] t1435 = true := by
  decide +kernel
def t1434 : CertTree := (.dual 20 [(1,p 0x175d754941c4a0c3cf1883122082),(1,p 0x175d74c941c420c3cd1483122082),(2,p 0x175d74c841c420c3c910830e1882),(3,p 0x2e5294)] [])
theorem t1434_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,4,0,0,0,0] [] [] t1434 = true := by
  decide +kernel
def t1433 : CertTree := (.dual 10000 [(550,p 0x175d75d728e612728f1c831a3082),(207,p 0x175d75d320e610728d1883162882),(137,p 0x2ebae99e39cc10840e1882),(92,p 0xbaeaa639ce10840e1882),(253,p 0x5d75531ce70e1882),(137,p 0x5d75511ce70e1882),(92,p 0x5d74d11ce70e1882)] [])
theorem t1433_ok : checkTreeNode 12 85 5 [2,0,3,0,4,1,0,0,0,0,0] [] [] t1433 = true := by
  decide +kernel
def t1432 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t1432_ok : checkTreeNode 12 85 5 [2,0,3,4,0,1,0,0,0,0,0] [] [] t1432 = true := by
  decide +kernel
def t1431 : CertTree := (.dual 10000 [(81,p 0x175d75d528e62268c41842082102),(204,p 0x175d75d324e62268c41842082102),(81,p 0x175d75d324e62268a41842082102),(569,p 0x175d75d320e61e68a41842082102),(81,p 0x5d75d74c83987922106),(244,p 0x5d75533c73986922106),(1260,p 0x5d74d13c73986922106),(244,p 0x5d74c8420314a),(2439,p 0x5ad6)] [])
theorem t1431_ok : checkTreeNode 12 85 5 [2,4,3,0,0,1,0,0,0,0,0] [] [] t1431 = true := by
  decide +kernel
def t1430 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f1883162882),(1,p 0x2ebaeba641cc3cd1483122082),(2,p 0x2ebaeba241cc3cd1083122082),(3,p 0xbaeba288e730d14840e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t1430_ok : checkTreeNode 12 85 5 [2,0,3,0,0,1,0,0,0,0,0] [4] [] t1430 = true := by
  decide +kernel
def t1411 : CertTree := (.dual 10003 [(93,p 0x2eba6498a3cd2cb),(561,p 0x2eba6418a3cd2cb),(94,p 0x2eba6418a3cb2cb),(327,p 0x2679e398a2c71c7),(514,p 0x2679a318a2c71c7),(93,p 0x79a318a2c7145),(94,p 0x39ce145),(280,p 0x143),(2991,p 0x3)] [])
theorem t1411_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,3,4,2] [] [] t1411 = true := by
  decide +kernel
def t1410 : CertTree := (.dual 10003 [(1429,p 0xb96a48b5209a2418a34b2c7),(1428,p 0x5294143)] [])
theorem t1410_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,4,3,0,2] [] [] t1410 = true := by
  decide +kernel
def t1409 : CertTree := (.dual 10000 [(833,p 0xb96a4972d0722418a3cb2cb),(834,p 0xb96a49121071e398a2c71c7)] [])
theorem t1409_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,4,0,3,0,2] [] [] t1409 = true := by
  decide +kernel
def t1408 : CertTree := (.dual 10002 [(367,p 0xb96a4975cb39859ca44f34d),(232,p 0xb96a4974c839841ca3cd34d),(61,p 0xb96a49344739839ca3471c7),(391,p 0xb96a4933c739839ca3471c7),(61,p 0x5cb52489e39cc2c71c7),(881,p 0x2d4a108407145),(195,p 0x5a94143),(2910,p 0x3)] [])
theorem t1408_ok : checkTreeNode 12 85 5 [0,0,0,0,1,4,0,0,3,0,2] [] [] t1408 = true := by
  decide +kernel
def t1407 : CertTree := (.dual 10003 [(714,p 0xb96a4974d11cc50e620b249),(715,p 0xb96a4974d11cc50c620b249),(357,p 0x172d491e398c145),(714,p 0x143)] [])
theorem t1407_ok : checkTreeNode 12 85 5 [0,0,0,4,1,0,0,0,3,0,2] [] [] t1407 = true := by
  decide +kernel
def t1406 : CertTree := (.dual 10002 [(244,p 0xb96a4975d320c51e31062cb),(61,p 0xb96a4974d11cc51a29062cb),(549,p 0xb96a4974d11cc51a2906249),(61,p 0xb96a4974cf1cc5162906249),(183,p 0xb96a4974cf1cc5162906247),(61,p 0xb96a4934cf1cc5162906247),(670,p 0xb96a4933cf1cc51221061c7)] [])
theorem t1406_ok : checkTreeNode 12 85 5 [0,0,4,0,1,0,0,0,3,0,2] [] [] t1406 = true := by
  decide +kernel
def t1405 : CertTree := (.dual 10004 [(455,p 0xb96a4975d324c51e68a310b),(454,p 0xb96a4974cf1cc51a58a3107),(455,p 0xb96a49344f1cc5163863107),(454,p 0xb96a4913cd18c5163863105)] [])
theorem t1405_ok : checkTreeNode 12 85 5 [0,4,0,0,1,0,0,0,3,0,2] [] [] t1405 = true := by
  decide +kernel
def t1404 : CertTree := (.branch false t4127 [(1,t4128),(2,t4129),(3,t4130),(5,t4131),(6,t4132),(7,t4133),(9,t4134)])
theorem t1404_ok : checkTreeNode 12 85 5 [4,0,0,0,1,0,0,0,3,0,2] [] [] t1404 = true := by
  dsimp only [t1404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4127_ok,t4128_ok,t4129_ok,t4130_ok,t4131_ok,t4132_ok,t4133_ok,t4134_ok]
  decide +kernel
def t1403 : CertTree := (.dual 48 [(2,p 0x172d492eba6418a3cd2cb),(1,p 0x172d492e9a2398a34b249),(2,p 0x172d492e8a2398a349249),(3,p 0x172d492289e318a2c71c7),(1,p 0x16a5113c63182108145),(15,p 0x3)] [])
theorem t1403_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,3,0,2] [4] [] t1403 = true := by
  decide +kernel
def t1402 : CertTree := (.dual 10001 [(366,p 0x5d75d120c51a31062cb),(122,p 0x5d74d120c51a31062c9),(366,p 0x5d745120c5162906247),(853,p 0x5d344f1cc51629061c7),(244,p 0x9a279a318a1c7)] [])
theorem t1402_ok : checkTreeNode 12 85 5 [0,0,3,0,1,0,0,0,0,4,2] [] [] t1402 = true := by
  decide +kernel
def t1401 : CertTree := (.dual 10002 [(244,p 0xb96a4975d320c51e31062cb),(61,p 0xb96a4974d11cc51a29062cb),(549,p 0xb96a4974d11cc51a2906249),(61,p 0xb96a4974cf1cc5162906249),(183,p 0xb96a4974cf1cc5162906247),(61,p 0xb96a4934cf1cc5162906247),(670,p 0xb96a4933cf1cc51221061c7)] [])
theorem t1401_ok : checkTreeNode 12 85 5 [0,0,3,0,1,0,0,0,4,0,2] [] [] t1401 = true := by
  decide +kernel
def t1400 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a29062c7),(1428,p 0x5294143)] [])
theorem t1400_ok : checkTreeNode 12 85 5 [0,0,3,0,1,0,0,4,0,0,2] [] [] t1400 = true := by
  decide +kernel
def t1399 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51a31062cb),(834,p 0xbae890838f1cc51221061c7)] [])
theorem t1399_ok : checkTreeNode 12 85 5 [0,0,3,0,1,0,4,0,0,0,2] [] [] t1399 = true := by
  decide +kernel
def t1398 : CertTree := (.dual 10001 [(444,p 0xbaebae51cc24e51e390634d),(223,p 0xbaeba241cc20e51a31062c9),(222,p 0xbaeba241cc1ce51a31062c7),(667,p 0xbae89e39cc1c7)] [])
theorem t1398_ok : checkTreeNode 12 85 5 [0,0,3,0,1,4,0,0,0,0,2] [] [] t1398 = true := by
  decide +kernel
def t1397 : CertTree := (.dual 48 [(2,p 0xbaebae990628731031862cb),(1,p 0x5d75d34473143188249),(2,p 0x5d75d14473143188249),(3,p 0x2eba289e318a1c7),(1,p 0xb52889e318c145),(15,p 0x3)] [])
theorem t1397_ok : checkTreeNode 12 85 5 [0,0,3,4,1,0,0,0,0,0,2] [] [] t1397 = true := by
  decide +kernel
def t1396 : CertTree := (.dual 10000 [(833,p 0xbaeba6890628d18830a410b),(834,p 0x175d344f1cc50a4207),(833,p 0xba688e7387)] [])
theorem t1396_ok : checkTreeNode 12 85 5 [0,4,3,0,1,0,0,0,0,0,2] [] [] t1396 = true := by
  decide +kernel
def t1395 : CertTree := (.branch false t4119 [(1,t4120),(3,t4121),(5,t4122),(6,t4123),(7,t4124),(8,t4125),(9,t4126)])
theorem t1395_ok : checkTreeNode 12 85 5 [4,0,3,0,1,0,0,0,0,0,2] [] [] t1395 = true := by
  dsimp only [t1395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4119_ok,t4120_ok,t4121_ok,t4122_ok,t4123_ok,t4124_ok,t4125_ok,t4126_ok]
  decide +kernel
def t1394 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e31062cb),(1,p 0x175d74d11cc51a2906249),(2,p 0x175d74511cc51a2106249),(3,p 0x5d74513c631429081c7),(1,p 0x16a5113c63182108145),(15,p 0x3)] [])
theorem t1394_ok : checkTreeNode 12 85 5 [0,0,3,0,1,0,0,0,0,0,2] [4] [] t1394 = true := by
  decide +kernel
def t353 : CertTree := (.branch false t1430 [(1,t1431),(3,t1432),(4,t1433),(6,t1434),(7,t1435),(8,t1436),(9,t1437),(10,t1438)])
theorem t353_ok : checkTreeNode 12 85 4 [2,0,3,0,0,1,0,0,0,0,0] [] [] t353 = true := by
  dsimp only [t353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1430_ok,t1431_ok,t1432_ok,t1433_ok,t1434_ok,t1435_ok,t1436_ok,t1437_ok,t1438_ok]
  decide +kernel
def t351 : CertTree := (.dual 48 [(2,p 0x5d75d75c939889e6962882),(1,p 0x5d75d74c839879a5922082),(2,p 0x5d75d744839879a4922082),(3,p 0x5d75d144739869638e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t351_ok : checkTreeNode 12 85 4 [2,0,0,0,0,1,0,0,0,0,0] [3] [] t351 = true := by
  decide +kernel
def t349 : CertTree := (.branch false t1403 [(0,t1404),(1,t1405),(2,t1406),(3,t1407),(5,t1408),(6,t1409),(7,t1410),(9,t1411)])
theorem t349_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,3,0,2] [] [] t349 = true := by
  dsimp only [t349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1403_ok,t1404_ok,t1405_ok,t1406_ok,t1407_ok,t1408_ok,t1409_ok,t1410_ok,t1411_ok]
  decide +kernel
def t348 : CertTree := (.dual 10003 [(1429,p 0x175cb4a09a2418a34b2c7),(1428,p 0x5294143)] [])
theorem t348_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,3,0,0,2] [] [] t348 = true := by
  decide +kernel
def t347 : CertTree := (.dual 10000 [(833,p 0x175d72d0722418a3cb2cb),(834,p 0x175d121071e398a2c71c7)] [])
theorem t347_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,3,0,0,0,2] [] [] t347 = true := by
  decide +kernel
def t346 : CertTree := (.dual 10002 [(367,p 0x175d75cb39859ca44f34d),(232,p 0x175d74c839841ca3cd34d),(61,p 0x175d344739839ca3471c7),(391,p 0x175d33c739839ca3471c7),(61,p 0xbae89e39cc2c71c7),(881,p 0x2e9908407145),(195,p 0x5a94143),(2910,p 0x3)] [])
theorem t346_ok : checkTreeNode 12 85 4 [0,0,0,0,1,3,0,0,0,0,2] [] [] t346 = true := by
  decide +kernel
def t345 : CertTree := (.dual 10003 [(81,p 0x175d75d320c50e620d34d),(651,p 0x175d75d320c50e620d2cb),(81,p 0x175d74d11cc50e620d2cb),(163,p 0x175d74d11cc50c620b249),(81,p 0x175d53cf1cc50c620b249),(163,p 0xb96948f3463143188145),(4552,p 0x3)] [])
theorem t345_ok : checkTreeNode 12 85 4 [0,0,0,3,1,0,0,0,0,0,2] [] [] t345 = true := by
  decide +kernel
def t344 : CertTree := (.branch false t1394 [(0,t1395),(1,t1396),(3,t1397),(5,t1398),(6,t1399),(7,t1400),(8,t1401),(9,t1402)])
theorem t344_ok : checkTreeNode 12 85 4 [0,0,3,0,1,0,0,0,0,0,2] [] [] t344 = true := by
  dsimp only [t344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1394_ok,t1395_ok,t1396_ok,t1397_ok,t1398_ok,t1399_ok,t1400_ok,t1401_ok,t1402_ok]
  decide +kernel
end Pure12L85
