import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200960 : CertTree := (.conflictDup 4 6 7 9)
theorem t200960_ok : checkTreeNode 12 85 14 [2,4,0,1,10,8,7,13,5,9,3] [] [] t200960 = true := by
  decide +kernel
def t200959 : CertTree := (.conflictDup 1 3 8 11)
theorem t200959_ok : checkTreeNode 12 85 14 [2,4,13,1,10,8,7,0,5,9,3] [] [] t200959 = true := by
  decide +kernel
def t200958 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200958_ok : checkTreeNode 12 85 14 [2,4,0,1,10,8,7,0,5,9,3] [13] [] t200958 = true := by
  decide +kernel
def t185053 : CertTree := (.branch false t200958 [(2,t200959),(7,t200960)])
theorem t185053_ok : checkTreeNode 12 85 13 [2,4,0,1,10,8,7,0,5,9,3] [] [] t185053 = true := by
  dsimp only [t185053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200958_ok,t200959_ok,t200960_ok]
  decide +kernel
def t156065 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156065_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,8,11,5,7,3] [] [] t156065 = true := by
  decide +kernel
def t156064 : CertTree := (.conflictDup 3 5 8 10)
theorem t156064_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,8,0,5,7,3] [] [] t156064 = true := by
  decide +kernel
def t156063 : CertTree := (.conflictDup 1 3 8 11)
theorem t156063_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,8,0,5,7,3] [] [] t156063 = true := by
  decide +kernel
def t156062 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156062_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,8,0,5,7,3] [11] [] t156062 = true := by
  decide +kernel
def t156061 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t156061_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,9,11,5,7,3] [] [] t156061 = true := by
  decide +kernel
def t156060 : CertTree := (.conflictDup 3 5 8 10)
theorem t156060_ok : checkTreeNode 12 85 12 [2,4,0,1,11,8,9,0,5,7,3] [] [] t156060 = true := by
  decide +kernel
def t156059 : CertTree := (.conflictDup 1 3 8 11)
theorem t156059_ok : checkTreeNode 12 85 12 [2,4,11,1,0,8,9,0,5,7,3] [] [] t156059 = true := by
  decide +kernel
def t156058 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156058_ok : checkTreeNode 12 85 12 [2,4,0,1,0,8,9,0,5,7,3] [11] [] t156058 = true := by
  decide +kernel
def t156057 : CertTree := (.advance 9 11 t185053)
theorem t156057_ok : checkTreeNode 12 85 12 [2,4,0,1,10,8,7,0,5,9,3] [] [] t156057 = true := by
  dsimp only [t156057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185053_ok]
  decide +kernel
def t116181 : CertTree := (.branch false t156062 [(2,t156063),(4,t156064),(7,t156065)])
theorem t116181_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,8,0,5,7,3] [] [] t116181 = true := by
  dsimp only [t116181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156062_ok,t156063_ok,t156064_ok,t156065_ok]
  decide +kernel
def t116180 : CertTree := (.branch false t156058 [(2,t156059),(4,t156060),(7,t156061)])
theorem t116180_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,9,0,5,7,3] [] [] t116180 = true := by
  dsimp only [t116180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156058_ok,t156059_ok,t156060_ok,t156061_ok]
  decide +kernel
def t116179 : CertTree := (.conflictDup 6 8 8 11)
theorem t116179_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,7,10,5,9,3] [] [] t116179 = true := by
  decide +kernel
def t116178 : CertTree := (.advance 3 5 t156057)
theorem t116178_ok : checkTreeNode 12 85 11 [2,4,0,1,10,8,7,0,5,9,3] [] [] t116178 = true := by
  dsimp only [t116178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156057_ok]
  decide +kernel
def t116177 : CertTree := (.conflictDup 0 4 8 11)
theorem t116177_ok : checkTreeNode 12 85 11 [2,4,10,1,0,8,7,0,5,9,3] [] [] t116177 = true := by
  decide +kernel
def t116176 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116176_ok : checkTreeNode 12 85 11 [2,4,0,1,0,8,7,0,5,9,3] [10] [] t116176 = true := by
  decide +kernel
def t116175 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116175_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,9,5,8,3] [] [] t116175 = true := by
  decide +kernel
def t116174 : CertTree := (.conflictDup 3 5 9 11)
theorem t116174_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,9,5,8,3] [] [] t116174 = true := by
  decide +kernel
def t116173 : CertTree := (.conflictDup 2 4 9 11)
theorem t116173_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,9,5,8,3] [] [] t116173 = true := by
  decide +kernel
def t116172 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116172_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,9,5,8,3] [10] [] t116172 = true := by
  decide +kernel
def t116171 : CertTree := (.conflictDup 5 7 8 11)
theorem t116171_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,8,5,9,3] [] [] t116171 = true := by
  decide +kernel
def t116170 : CertTree := (.conflictDup 4 6 8 11)
theorem t116170_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,8,5,9,3] [] [] t116170 = true := by
  decide +kernel
def t116169 : CertTree := (.conflictDup 0 4 8 11)
theorem t116169_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,8,5,9,3] [] [] t116169 = true := by
  decide +kernel
def t116168 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116168_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,8,5,9,3] [10] [] t116168 = true := by
  decide +kernel
def t116167 : CertTree := (.conflictDup 5 7 7 9)
theorem t116167_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,8,10,5,9,3] [] [] t116167 = true := by
  decide +kernel
def t116166 : CertTree := (.conflictDup 4 6 8 11)
theorem t116166_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,8,0,5,9,3] [] [] t116166 = true := by
  decide +kernel
def t116165 : CertTree := (.conflictDup 0 4 8 11)
theorem t116165_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,8,0,5,9,3] [] [] t116165 = true := by
  decide +kernel
def t116164 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116164_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,8,0,5,9,3] [10] [] t116164 = true := by
  decide +kernel
def t77102 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t77102_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,8,9,5,7,3] [] [] t77102 = true := by
  decide +kernel
def t77101 : CertTree := (.advance 9 11 t116181)
theorem t77101_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,8,0,5,7,3] [] [] t77101 = true := by
  dsimp only [t77101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116181_ok]
  decide +kernel
def t77100 : CertTree := (.conflictDup 3 5 9 11)
theorem t77100_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,8,0,5,7,3] [] [] t77100 = true := by
  decide +kernel
def t77099 : CertTree := (.conflictDup 2 4 9 11)
theorem t77099_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,8,0,5,7,3] [] [] t77099 = true := by
  decide +kernel
def t77098 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77098_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,8,0,5,7,3] [9] [] t77098 = true := by
  decide +kernel
def t77097 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77097_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,0,9,5,7,3] [] [] t77097 = true := by
  decide +kernel
def t77096 : CertTree := (.advance 9 11 t116180)
theorem t77096_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,9,0,5,7,3] [] [] t77096 = true := by
  dsimp only [t77096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116180_ok]
  decide +kernel
def t77095 : CertTree := (.conflictDup 3 5 9 11)
theorem t77095_ok : checkTreeNode 12 85 10 [2,4,0,1,9,8,0,0,5,7,3] [] [] t77095 = true := by
  decide +kernel
def t77094 : CertTree := (.conflictDup 2 4 9 11)
theorem t77094_ok : checkTreeNode 12 85 10 [2,4,9,1,0,8,0,0,5,7,3] [] [] t77094 = true := by
  decide +kernel
def t77093 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77093_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,0,0,5,7,3] [9] [] t77093 = true := by
  decide +kernel
def t77092 : CertTree := (.conflictDup 6 8 8 11)
theorem t77092_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,7,9,5,8,3] [] [] t77092 = true := by
  decide +kernel
def t77091 : CertTree := (.conflictDup 5 7 8 11)
theorem t77091_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,7,0,5,8,3] [] [] t77091 = true := by
  decide +kernel
def t77090 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t77090_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,7,0,5,8,3] [] [] t77090 = true := by
  decide +kernel
def t77089 : CertTree := (.conflictDup 0 4 8 11)
theorem t77089_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,7,0,5,8,3] [] [] t77089 = true := by
  decide +kernel
def t77088 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77088_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,7,0,5,8,3] [9] [] t77088 = true := by
  decide +kernel
def t77087 : CertTree := (.branch false t116176 [(2,t116177),(4,t116178),(7,t116179)])
theorem t77087_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,7,0,5,9,3] [] [] t77087 = true := by
  dsimp only [t77087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116176_ok,t116177_ok,t116178_ok,t116179_ok]
  decide +kernel
def t77086 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77086_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,7,9,5,0,3] [] [] t77086 = true := by
  decide +kernel
def t77085 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t77085_ok : checkTreeNode 12 85 10 [2,4,0,1,9,8,7,0,5,0,3] [] [] t77085 = true := by
  decide +kernel
def t77084 : CertTree := (.conflictDup 0 3 5 7)
theorem t77084_ok : checkTreeNode 12 85 10 [2,4,9,1,0,8,7,0,5,0,3] [] [] t77084 = true := by
  decide +kernel
def t77083 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77083_ok : checkTreeNode 12 85 10 [2,4,0,1,0,8,7,0,5,0,3] [9] [] t77083 = true := by
  decide +kernel
def t77082 : CertTree := (.branch false t116172 [(2,t116173),(4,t116174),(6,t116175)])
theorem t77082_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,9,5,8,3] [] [] t77082 = true := by
  dsimp only [t77082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116172_ok,t116173_ok,t116174_ok,t116175_ok]
  decide +kernel
def t77081 : CertTree := (.conflictDup 5 7 8 11)
theorem t77081_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,9,0,5,8,3] [] [] t77081 = true := by
  decide +kernel
def t77080 : CertTree := (.conflictDup 4 6 8 11)
theorem t77080_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,0,0,5,8,3] [] [] t77080 = true := by
  decide +kernel
def t77079 : CertTree := (.conflictDup 0 4 8 11)
theorem t77079_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,0,0,5,8,3] [] [] t77079 = true := by
  decide +kernel
def t77078 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77078_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,0,5,8,3] [9] [] t77078 = true := by
  decide +kernel
def t77077 : CertTree := (.branch false t116168 [(2,t116169),(4,t116170),(6,t116171)])
theorem t77077_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,8,5,9,3] [] [] t77077 = true := by
  dsimp only [t77077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116168_ok,t116169_ok,t116170_ok,t116171_ok]
  decide +kernel
def t77076 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77076_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,9,8,5,0,3] [] [] t77076 = true := by
  decide +kernel
def t77075 : CertTree := (.dual 10001 [(526,p 0xb96a48b520b92730939441c834618830c2),(527,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t77075_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,0,8,5,0,3] [] [] t77075 = true := by
  decide +kernel
def t77074 : CertTree := (.conflictDup 1 3 7 9)
theorem t77074_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,0,8,5,0,3] [] [] t77074 = true := by
  decide +kernel
def t77073 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t77073_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,8,5,0,3] [9] [] t77073 = true := by
  decide +kernel
def t77072 : CertTree := (.branch false t116164 [(2,t116165),(4,t116166),(7,t116167)])
theorem t77072_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,8,0,5,9,3] [] [] t77072 = true := by
  dsimp only [t77072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116164_ok,t116165_ok,t116166_ok,t116167_ok]
  decide +kernel
def t77071 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77071_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,8,9,5,0,3] [] [] t77071 = true := by
  decide +kernel
def t77070 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t77070_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,8,0,5,0,3] [] [] t77070 = true := by
  decide +kernel
def t77069 : CertTree := (.conflictDup 0 3 5 7)
theorem t77069_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,8,0,5,0,3] [] [] t77069 = true := by
  decide +kernel
def t77068 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77068_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,8,0,5,0,3] [9] [] t77068 = true := by
  decide +kernel
def t41697 : CertTree := (.dual 25 [(1,p 0x2e99e39482c418820c2),(3,p 0x2679a314824418820c2),(3,p 0x1e6962948)] [])
theorem t41697_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,8,5,7,3] [] [] t41697 = true := by
  decide +kernel
def t41696 : CertTree := (.branch false t77098 [(2,t77099),(4,t77100),(5,t77101),(7,t77102)])
theorem t41696_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,8,0,5,7,3] [] [] t41696 = true := by
  dsimp only [t41696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77098_ok,t77099_ok,t77100_ok,t77101_ok,t77102_ok]
  decide +kernel
def t41695 : CertTree := (.branch false t77093 [(2,t77094),(4,t77095),(6,t77096),(7,t77097)])
theorem t41695_ok : checkTreeNode 12 85 9 [2,4,0,1,0,8,0,0,5,7,3] [] [] t41695 = true := by
  dsimp only [t41695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77093_ok,t77094_ok,t77095_ok,t77096_ok,t77097_ok]
  decide +kernel
def t41694 : CertTree := (.dual 8 [(1,p 0x5d344731439882c518820c2),(1,p 0x89e318c)] [])
theorem t41694_ok : checkTreeNode 12 85 9 [2,4,0,1,8,0,0,0,5,7,3] [] [] t41694 = true := by
  decide +kernel
def t41693 : CertTree := (.conflictDup 0 4 8 11)
theorem t41693_ok : checkTreeNode 12 85 9 [2,4,8,1,0,0,0,0,5,7,3] [] [] t41693 = true := by
  decide +kernel
def t41692 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t41692_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,0,5,7,3] [8] [] t41692 = true := by
  decide +kernel
def t41691 : CertTree := (.branch false t77088 [(2,t77089),(4,t77090),(5,t77091),(7,t77092)])
theorem t41691_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,7,0,5,8,3] [] [] t41691 = true := by
  dsimp only [t41691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77088_ok,t77089_ok,t77090_ok,t77091_ok,t77092_ok]
  decide +kernel
def t41690 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41690_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,7,8,5,0,3] [] [] t41690 = true := by
  decide +kernel
def t41689 : CertTree := (.branch false t77083 [(2,t77084),(4,t77085),(7,t77086),(9,t77087)])
theorem t41689_ok : checkTreeNode 12 85 9 [2,4,0,1,0,8,7,0,5,0,3] [] [] t41689 = true := by
  dsimp only [t41689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77083_ok,t77084_ok,t77085_ok,t77086_ok,t77087_ok]
  decide +kernel
def t41688 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41688_ok : checkTreeNode 12 85 9 [2,4,0,1,8,0,7,0,5,0,3] [] [] t41688 = true := by
  decide +kernel
def t41687 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41687_ok : checkTreeNode 12 85 9 [2,4,8,1,0,0,7,0,5,0,3] [] [] t41687 = true := by
  decide +kernel
def t41686 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41686_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,7,0,5,0,3] [8] [] t41686 = true := by
  decide +kernel
def t41685 : CertTree := (.branch false t77078 [(2,t77079),(4,t77080),(6,t77081),(7,t77082)])
theorem t41685_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,0,5,8,3] [] [] t41685 = true := by
  dsimp only [t41685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77078_ok,t77079_ok,t77080_ok,t77081_ok,t77082_ok]
  decide +kernel
def t41684 : CertTree := (.branch false t77073 [(2,t77074),(4,t77075),(6,t77076),(9,t77077)])
theorem t41684_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,8,5,0,3] [] [] t41684 = true := by
  dsimp only [t41684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77073_ok,t77074_ok,t77075_ok,t77076_ok,t77077_ok]
  decide +kernel
def t41683 : CertTree := (.branch false t77068 [(2,t77069),(4,t77070),(7,t77071),(9,t77072)])
theorem t41683_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,8,0,5,0,3] [] [] t41683 = true := by
  dsimp only [t41683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77068_ok,t77069_ok,t77070_ok,t77071_ok,t77072_ok]
  decide +kernel
def t41682 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t41682_ok : checkTreeNode 12 85 9 [2,4,0,1,8,7,0,0,5,0,3] [] [] t41682 = true := by
  decide +kernel
def t41681 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41681_ok : checkTreeNode 12 85 9 [2,4,8,1,0,7,0,0,5,0,3] [] [] t41681 = true := by
  decide +kernel
def t41680 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41680_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,0,5,0,3] [8] [] t41680 = true := by
  decide +kernel
def t20605 : CertTree := (.branch false t41692 [(2,t41693),(4,t41694),(5,t41695),(6,t41696),(7,t41697)])
theorem t20605_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,5,7,3] [] [] t20605 = true := by
  dsimp only [t20605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41692_ok,t41693_ok,t41694_ok,t41695_ok,t41696_ok,t41697_ok]
  decide +kernel
def t20604 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t20604_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,7,5,0,3] [] [] t20604 = true := by
  decide +kernel
def t20603 : CertTree := (.branch false t41686 [(2,t41687),(4,t41688),(5,t41689),(7,t41690),(9,t41691)])
theorem t20603_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,7,0,5,0,3] [] [] t20603 = true := by
  dsimp only [t20603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41686_ok,t41687_ok,t41688_ok,t41689_ok,t41690_ok,t41691_ok]
  decide +kernel
def t20602 : CertTree := (.branch false t41680 [(2,t41681),(4,t41682),(6,t41683),(7,t41684),(9,t41685)])
theorem t20602_ok : checkTreeNode 12 85 8 [2,4,0,1,0,7,0,0,5,0,3] [] [] t20602 = true := by
  dsimp only [t20602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41680_ok,t41681_ok,t41682_ok,t41683_ok,t41684_ok,t41685_ok]
  decide +kernel
def t20601 : CertTree := (.dual 10003 [(526,p 0x2e5a925d74c8314398834518828c2),(527,p 0x2e5a925d33c731439882c518828c2),(1052,p 0xb52889e318c),(527,p 0xa528318c)] [])
theorem t20601_ok : checkTreeNode 12 85 8 [2,4,0,1,7,0,0,0,5,0,3] [] [] t20601 = true := by
  decide +kernel
def t20600 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t20600_ok : checkTreeNode 12 85 8 [2,4,7,1,0,0,0,0,5,0,3] [] [] t20600 = true := by
  decide +kernel
def t20599 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t20599_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,5,0,3] [7] [] t20599 = true := by
  decide +kernel
def t9553 : CertTree := (.branch false t20599 [(2,t20600),(4,t20601),(5,t20602),(6,t20603),(7,t20604),(9,t20605)])
theorem t9553_ok : checkTreeNode 12 85 7 [2,4,0,1,0,0,0,0,5,0,3] [] [] t9553 = true := by
  dsimp only [t9553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20599_ok,t20600_ok,t20601_ok,t20602_ok,t20603_ok,t20604_ok,t20605_ok]
  decide +kernel
def t3807 : CertTree := (.advance 0 2 t9553)
theorem t3807_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,5,0,3] [] [] t3807 = true := by
  dsimp only [t3807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9553_ok]
  decide +kernel
end Pure12L85
