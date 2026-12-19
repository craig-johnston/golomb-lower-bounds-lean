import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211018 : CertTree := (.conflictDup 2 4 7 9)
theorem t211018_ok : checkTreeNode 12 85 18 [1,6,17,3,10,8,4,15,5,9,2] [] [] t211018 = true := by
  decide +kernel
def t211017 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211017_ok : checkTreeNode 12 85 18 [1,6,0,3,10,8,4,15,5,9,2] [17] [] t211017 = true := by
  decide +kernel
def t210559 : CertTree := (.branch false t211017 [(2,t211018)])
theorem t210559_ok : checkTreeNode 12 85 17 [1,6,0,3,10,8,4,15,5,9,2] [] [] t210559 = true := by
  dsimp only [t210559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211017_ok,t211018_ok]
  decide +kernel
def t209217 : CertTree := (.advance 8 11 t210559)
theorem t209217_ok : checkTreeNode 12 85 16 [1,6,0,3,10,8,4,15,5,9,2] [] [] t209217 = true := by
  dsimp only [t209217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210559_ok]
  decide +kernel
def t209216 : CertTree := (.conflictDup 0 3 4 7)
theorem t209216_ok : checkTreeNode 12 85 16 [1,6,15,3,10,8,4,0,5,9,2] [] [] t209216 = true := by
  decide +kernel
def t209215 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209215_ok : checkTreeNode 12 85 16 [1,6,0,3,10,8,4,0,5,9,2] [15] [] t209215 = true := by
  decide +kernel
def t205001 : CertTree := (.branch false t209215 [(2,t209216),(7,t209217)])
theorem t205001_ok : checkTreeNode 12 85 15 [1,6,0,3,10,8,4,0,5,9,2] [] [] t205001 = true := by
  dsimp only [t205001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209215_ok,t209216_ok,t209217_ok]
  decide +kernel
def t194043 : CertTree := (.conflictDup 4 6 7 9)
theorem t194043_ok : checkTreeNode 12 85 14 [1,7,0,3,12,6,4,13,5,9,2] [] [] t194043 = true := by
  decide +kernel
def t194042 : CertTree := (.conflictDup 2 4 8 11)
theorem t194042_ok : checkTreeNode 12 85 14 [1,7,13,3,12,6,4,0,5,9,2] [] [] t194042 = true := by
  decide +kernel
def t194041 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194041_ok : checkTreeNode 12 85 14 [1,7,0,3,12,6,4,0,5,9,2] [13] [] t194041 = true := by
  decide +kernel
def t194040 : CertTree := (.conflictDup 1 4 6 9)
theorem t194040_ok : checkTreeNode 12 85 14 [1,7,12,3,0,6,4,13,5,9,2] [] [] t194040 = true := by
  decide +kernel
def t194039 : CertTree := (.conflictDup 3 5 8 11)
theorem t194039_ok : checkTreeNode 12 85 14 [1,7,12,3,13,6,4,0,5,9,2] [] [] t194039 = true := by
  decide +kernel
def t194038 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t194038_ok : checkTreeNode 12 85 14 [1,7,12,3,0,6,4,0,5,9,2] [13] [] t194038 = true := by
  decide +kernel
def t194037 : CertTree := (.advance 8 10 t205001)
theorem t194037_ok : checkTreeNode 12 85 14 [1,6,0,3,10,8,4,0,5,9,2] [] [] t194037 = true := by
  dsimp only [t194037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205001_ok]
  decide +kernel
def t172302 : CertTree := (.conflictDup 6 8 8 11)
theorem t172302_ok : checkTreeNode 12 85 13 [1,7,0,3,0,6,4,12,5,9,2] [] [] t172302 = true := by
  decide +kernel
def t172301 : CertTree := (.branch false t194041 [(2,t194042),(7,t194043)])
theorem t172301_ok : checkTreeNode 12 85 13 [1,7,0,3,12,6,4,0,5,9,2] [] [] t172301 = true := by
  dsimp only [t172301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194041_ok,t194042_ok,t194043_ok]
  decide +kernel
def t172300 : CertTree := (.branch false t194038 [(4,t194039),(7,t194040)])
theorem t172300_ok : checkTreeNode 12 85 13 [1,7,12,3,0,6,4,0,5,9,2] [] [] t172300 = true := by
  dsimp only [t172300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194038_ok,t194039_ok,t194040_ok]
  decide +kernel
def t172299 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172299_ok : checkTreeNode 12 85 13 [1,7,0,3,0,6,4,0,5,9,2] [12] [] t172299 = true := by
  decide +kernel
def t172298 : CertTree := (.advance 3 5 t194037)
theorem t172298_ok : checkTreeNode 12 85 13 [1,6,0,3,10,8,4,0,5,9,2] [] [] t172298 = true := by
  dsimp only [t172298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194037_ok]
  decide +kernel
def t137732 : CertTree := (.branch false t172299 [(2,t172300),(4,t172301),(7,t172302)])
theorem t137732_ok : checkTreeNode 12 85 12 [1,7,0,3,0,6,4,0,5,9,2] [] [] t137732 = true := by
  dsimp only [t137732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172299_ok,t172300_ok,t172301_ok,t172302_ok]
  decide +kernel
def t137731 : CertTree := (.conflictDup 6 8 8 10)
theorem t137731_ok : checkTreeNode 12 85 12 [1,7,0,3,6,0,4,11,5,10,2] [] [] t137731 = true := by
  decide +kernel
def t137730 : CertTree := (.conflictDup 4 6 8 11)
theorem t137730_ok : checkTreeNode 12 85 12 [1,7,0,3,6,11,4,0,5,10,2] [] [] t137730 = true := by
  decide +kernel
def t137729 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t137729_ok : checkTreeNode 12 85 12 [1,7,11,3,6,0,4,0,5,10,2] [] [] t137729 = true := by
  decide +kernel
def t137728 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137728_ok : checkTreeNode 12 85 12 [1,7,0,3,6,0,4,0,5,10,2] [11] [] t137728 = true := by
  decide +kernel
def t137727 : CertTree := (.conflictDup 6 8 8 11)
theorem t137727_ok : checkTreeNode 12 85 12 [1,6,0,3,9,0,4,11,5,8,2] [] [] t137727 = true := by
  decide +kernel
def t137726 : CertTree := (.conflictDup 5 7 8 11)
theorem t137726_ok : checkTreeNode 12 85 12 [1,6,0,3,9,11,4,0,5,8,2] [] [] t137726 = true := by
  decide +kernel
def t137725 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t137725_ok : checkTreeNode 12 85 12 [1,6,11,3,9,0,4,0,5,8,2] [] [] t137725 = true := by
  decide +kernel
def t137724 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137724_ok : checkTreeNode 12 85 12 [1,6,0,3,9,0,4,0,5,8,2] [11] [] t137724 = true := by
  decide +kernel
def t137723 : CertTree := (.advance 5 7 t172298)
theorem t137723_ok : checkTreeNode 12 85 12 [1,6,0,3,10,8,4,0,5,9,2] [] [] t137723 = true := by
  dsimp only [t137723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172298_ok]
  decide +kernel
def t99186 : CertTree := (.advance 9 11 t137732)
theorem t99186_ok : checkTreeNode 12 85 11 [1,7,0,3,0,6,4,0,5,9,2] [] [] t99186 = true := by
  dsimp only [t99186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137732_ok]
  decide +kernel
def t99185 : CertTree := (.branch false t137728 [(2,t137729),(5,t137730),(7,t137731)])
theorem t99185_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,4,0,5,10,2] [] [] t99185 = true := by
  dsimp only [t99185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137728_ok,t137729_ok,t137730_ok,t137731_ok]
  decide +kernel
def t99184 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t99184_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,4,10,5,0,2] [] [] t99184 = true := by
  decide +kernel
def t99183 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t99183_ok : checkTreeNode 12 85 11 [1,7,0,3,6,10,4,0,5,0,2] [] [] t99183 = true := by
  decide +kernel
def t99182 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t99182_ok : checkTreeNode 12 85 11 [1,7,10,3,6,0,4,0,5,0,2] [] [] t99182 = true := by
  decide +kernel
def t99181 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t99181_ok : checkTreeNode 12 85 11 [1,7,0,3,6,0,4,0,5,0,2] [10] [] t99181 = true := by
  decide +kernel
def t99180 : CertTree := (.branch false t137724 [(2,t137725),(5,t137726),(7,t137727)])
theorem t99180_ok : checkTreeNode 12 85 11 [1,6,0,3,9,0,4,0,5,8,2] [] [] t99180 = true := by
  dsimp only [t99180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137724_ok,t137725_ok,t137726_ok,t137727_ok]
  decide +kernel
def t99179 : CertTree := (.conflictDup 6 8 8 10)
theorem t99179_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,4,10,5,9,2] [] [] t99179 = true := by
  decide +kernel
def t99178 : CertTree := (.advance 9 11 t137723)
theorem t99178_ok : checkTreeNode 12 85 11 [1,6,0,3,10,8,4,0,5,9,2] [] [] t99178 = true := by
  dsimp only [t99178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137723_ok]
  decide +kernel
def t99177 : CertTree := (.conflictDup 1 3 8 11)
theorem t99177_ok : checkTreeNode 12 85 11 [1,6,10,3,0,8,4,0,5,9,2] [] [] t99177 = true := by
  decide +kernel
def t99176 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t99176_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,4,0,5,9,2] [10] [] t99176 = true := by
  decide +kernel
def t99175 : CertTree := (.conflictDup 4 6 8 11)
theorem t99175_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,4,0,5,10,2] [] [] t99175 = true := by
  decide +kernel
def t99174 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99174_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,4,10,5,0,2] [] [] t99174 = true := by
  decide +kernel
def t99173 : CertTree := (.conflictDup 2 4 5 7)
theorem t99173_ok : checkTreeNode 12 85 11 [1,6,10,3,8,9,4,0,5,0,2] [] [] t99173 = true := by
  decide +kernel
def t99172 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99172_ok : checkTreeNode 12 85 11 [1,6,0,3,8,9,4,0,5,0,2] [10] [] t99172 = true := by
  decide +kernel
def t61252 : CertTree := (.conflictDup 6 8 8 11)
theorem t61252_ok : checkTreeNode 12 85 10 [1,0,0,3,7,0,4,9,5,6,2] [] [] t61252 = true := by
  decide +kernel
def t61251 : CertTree := (.conflictDup 5 7 8 11)
theorem t61251_ok : checkTreeNode 12 85 10 [1,0,0,3,7,9,4,0,5,6,2] [] [] t61251 = true := by
  decide +kernel
def t61250 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t61250_ok : checkTreeNode 12 85 10 [1,0,9,3,7,0,4,0,5,6,2] [] [] t61250 = true := by
  decide +kernel
def t61249 : CertTree := (.conflictDup 0 2 3 5)
theorem t61249_ok : checkTreeNode 12 85 10 [1,9,0,3,7,0,4,0,5,6,2] [] [] t61249 = true := by
  decide +kernel
def t61248 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t61248_ok : checkTreeNode 12 85 10 [1,0,0,3,7,0,4,0,5,6,2] [9] [] t61248 = true := by
  decide +kernel
def t61247 : CertTree := (.conflictDup 6 8 8 11)
theorem t61247_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,4,9,5,6,2] [] [] t61247 = true := by
  decide +kernel
def t61246 : CertTree := (.conflictDup 5 7 8 11)
theorem t61246_ok : checkTreeNode 12 85 10 [1,0,7,3,0,9,4,0,5,6,2] [] [] t61246 = true := by
  decide +kernel
def t61245 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t61245_ok : checkTreeNode 12 85 10 [1,0,7,3,9,0,4,0,5,6,2] [] [] t61245 = true := by
  decide +kernel
def t61244 : CertTree := (.conflictDup 0 2 2 4)
theorem t61244_ok : checkTreeNode 12 85 10 [1,9,7,3,0,0,4,0,5,6,2] [] [] t61244 = true := by
  decide +kernel
def t61243 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t61243_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,4,0,5,6,2] [9] [] t61243 = true := by
  decide +kernel
def t61242 : CertTree := (.advance 5 7 t99186)
theorem t61242_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,4,0,5,9,2] [] [] t61242 = true := by
  dsimp only [t61242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99186_ok]
  decide +kernel
def t61241 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61241_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,4,9,5,0,2] [] [] t61241 = true := by
  decide +kernel
def t61240 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t61240_ok : checkTreeNode 12 85 10 [1,7,0,3,9,6,4,0,5,0,2] [] [] t61240 = true := by
  decide +kernel
def t61239 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t61239_ok : checkTreeNode 12 85 10 [1,7,9,3,0,6,4,0,5,0,2] [] [] t61239 = true := by
  decide +kernel
def t61238 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61238_ok : checkTreeNode 12 85 10 [1,7,0,3,0,6,4,0,5,0,2] [9] [] t61238 = true := by
  decide +kernel
def t61237 : CertTree := (.branch false t99181 [(2,t99182),(5,t99183),(7,t99184),(9,t99185)])
theorem t61237_ok : checkTreeNode 12 85 10 [1,7,0,3,6,0,4,0,5,0,2] [] [] t61237 = true := by
  dsimp only [t61237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99181_ok,t99182_ok,t99183_ok,t99184_ok,t99185_ok]
  decide +kernel
def t61236 : CertTree := (.conflictDup 6 8 8 10)
theorem t61236_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,4,9,5,8,2] [] [] t61236 = true := by
  decide +kernel
def t61235 : CertTree := (.conflictDup 5 7 8 10)
theorem t61235_ok : checkTreeNode 12 85 10 [1,6,0,3,0,9,4,0,5,8,2] [] [] t61235 = true := by
  decide +kernel
def t61234 : CertTree := (.advance 9 11 t99180)
theorem t61234_ok : checkTreeNode 12 85 10 [1,6,0,3,9,0,4,0,5,8,2] [] [] t61234 = true := by
  dsimp only [t61234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99180_ok]
  decide +kernel
def t61233 : CertTree := (.conflictDup 1 3 8 11)
theorem t61233_ok : checkTreeNode 12 85 10 [1,6,9,3,0,0,4,0,5,8,2] [] [] t61233 = true := by
  decide +kernel
def t61232 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t61232_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,4,0,5,8,2] [9] [] t61232 = true := by
  decide +kernel
def t61231 : CertTree := (.branch false t99176 [(2,t99177),(4,t99178),(7,t99179)])
theorem t61231_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,4,0,5,9,2] [] [] t61231 = true := by
  dsimp only [t61231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99176_ok,t99177_ok,t99178_ok,t99179_ok]
  decide +kernel
def t61230 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61230_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,4,9,5,0,2] [] [] t61230 = true := by
  decide +kernel
def t61229 : CertTree := (.conflictDup 3 5 5 7)
theorem t61229_ok : checkTreeNode 12 85 10 [1,6,0,3,9,8,4,0,5,0,2] [] [] t61229 = true := by
  decide +kernel
def t61228 : CertTree := (.conflictDup 2 4 5 7)
theorem t61228_ok : checkTreeNode 12 85 10 [1,6,9,3,0,8,4,0,5,0,2] [] [] t61228 = true := by
  decide +kernel
def t61227 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61227_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,4,0,5,0,2] [9] [] t61227 = true := by
  decide +kernel
def t61226 : CertTree := (.conflictDup 3 5 9 11)
theorem t61226_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,4,0,5,9,2] [] [] t61226 = true := by
  decide +kernel
def t61225 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61225_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,4,9,5,0,2] [] [] t61225 = true := by
  decide +kernel
def t61224 : CertTree := (.branch false t99172 [(2,t99173),(7,t99174),(9,t99175)])
theorem t61224_ok : checkTreeNode 12 85 10 [1,6,0,3,8,9,4,0,5,0,2] [] [] t61224 = true := by
  dsimp only [t61224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99172_ok,t99173_ok,t99174_ok,t99175_ok]
  decide +kernel
def t61223 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61223_ok : checkTreeNode 12 85 10 [1,6,9,3,8,0,4,0,5,0,2] [] [] t61223 = true := by
  decide +kernel
def t61222 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61222_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,4,0,5,0,2] [9] [] t61222 = true := by
  decide +kernel
def t32501 : CertTree := (.branch false t61248 [(1,t61249),(2,t61250),(5,t61251),(7,t61252)])
theorem t32501_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,4,0,5,6,2] [] [] t32501 = true := by
  dsimp only [t32501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61248_ok,t61249_ok,t61250_ok,t61251_ok,t61252_ok]
  decide +kernel
def t32500 : CertTree := (.branch false t61243 [(1,t61244),(4,t61245),(5,t61246),(7,t61247)])
theorem t32500_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,4,0,5,6,2] [] [] t32500 = true := by
  dsimp only [t32500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61243_ok,t61244_ok,t61245_ok,t61246_ok,t61247_ok]
  decide +kernel
def t32499 : CertTree := (.conflictDup 6 8 8 10)
theorem t32499_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,8,5,7,2] [] [] t32499 = true := by
  decide +kernel
def t32498 : CertTree := (.conflictDup 4 6 8 11)
theorem t32498_ok : checkTreeNode 12 85 9 [1,0,0,3,8,6,4,0,5,7,2] [] [] t32498 = true := by
  decide +kernel
def t32497 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t32497_ok : checkTreeNode 12 85 9 [1,0,8,3,0,6,4,0,5,7,2] [] [] t32497 = true := by
  decide +kernel
def t32496 : CertTree := (.conflictDup 0 2 9 11)
theorem t32496_ok : checkTreeNode 12 85 9 [1,8,0,3,0,6,4,0,5,7,2] [] [] t32496 = true := by
  decide +kernel
def t32495 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t32495_ok : checkTreeNode 12 85 9 [1,0,0,3,0,6,4,0,5,7,2] [8] [] t32495 = true := by
  decide +kernel
def t32494 : CertTree := (.branch false t61238 [(2,t61239),(4,t61240),(7,t61241),(9,t61242)])
theorem t32494_ok : checkTreeNode 12 85 9 [1,7,0,3,0,6,4,0,5,0,2] [] [] t32494 = true := by
  dsimp only [t32494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61238_ok,t61239_ok,t61240_ok,t61241_ok,t61242_ok]
  decide +kernel
def t32493 : CertTree := (.advance 3 5 t61237)
theorem t32493_ok : checkTreeNode 12 85 9 [1,7,0,3,6,0,4,0,5,0,2] [] [] t32493 = true := by
  dsimp only [t32493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61237_ok]
  decide +kernel
def t32492 : CertTree := (.branch false t61232 [(2,t61233),(4,t61234),(5,t61235),(7,t61236)])
theorem t32492_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,0,5,8,2] [] [] t32492 = true := by
  dsimp only [t32492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61232_ok,t61233_ok,t61234_ok,t61235_ok,t61236_ok]
  decide +kernel
def t32491 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32491_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,8,5,0,2] [] [] t32491 = true := by
  decide +kernel
def t32490 : CertTree := (.branch false t61227 [(2,t61228),(4,t61229),(7,t61230),(9,t61231)])
theorem t32490_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,4,0,5,0,2] [] [] t32490 = true := by
  dsimp only [t32490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61227_ok,t61228_ok,t61229_ok,t61230_ok,t61231_ok]
  decide +kernel
def t32489 : CertTree := (.branch false t61222 [(2,t61223),(5,t61224),(7,t61225),(9,t61226)])
theorem t32489_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,4,0,5,0,2] [] [] t32489 = true := by
  dsimp only [t32489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61222_ok,t61223_ok,t61224_ok,t61225_ok,t61226_ok]
  decide +kernel
def t32488 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32488_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,4,0,5,0,2] [] [] t32488 = true := by
  decide +kernel
def t32487 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32487_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,0,5,0,2] [8] [] t32487 = true := by
  decide +kernel
def t16302 : CertTree := (.conflictDup 6 8 8 10)
theorem t16302_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,7,5,6,2] [] [] t16302 = true := by
  decide +kernel
def t16301 : CertTree := (.conflictDup 5 7 8 10)
theorem t16301_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,4,0,5,6,2] [] [] t16301 = true := by
  decide +kernel
def t16300 : CertTree := (.advance 9 11 t32501)
theorem t16300_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,4,0,5,6,2] [] [] t16300 = true := by
  dsimp only [t16300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32501_ok]
  decide +kernel
def t16299 : CertTree := (.advance 9 11 t32500)
theorem t16299_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,4,0,5,6,2] [] [] t16299 = true := by
  dsimp only [t16299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32500_ok]
  decide +kernel
def t16298 : CertTree := (.conflictDup 0 2 9 11)
theorem t16298_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,4,0,5,6,2] [] [] t16298 = true := by
  decide +kernel
def t16297 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t16297_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,0,5,6,2] [7] [] t16297 = true := by
  decide +kernel
def t16296 : CertTree := (.branch false t32495 [(1,t32496),(2,t32497),(4,t32498),(7,t32499)])
theorem t16296_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,4,0,5,7,2] [] [] t16296 = true := by
  dsimp only [t16296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32495_ok,t32496_ok,t32497_ok,t32498_ok,t32499_ok]
  decide +kernel
def t16295 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16295_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,4,7,5,0,2] [] [] t16295 = true := by
  decide +kernel
def t16294 : CertTree := (.conflictDup 3 5 5 7)
theorem t16294_ok : checkTreeNode 12 85 8 [1,0,0,3,7,6,4,0,5,0,2] [] [] t16294 = true := by
  decide +kernel
def t16293 : CertTree := (.conflictDup 2 4 5 7)
theorem t16293_ok : checkTreeNode 12 85 8 [1,0,7,3,0,6,4,0,5,0,2] [] [] t16293 = true := by
  decide +kernel
def t16292 : CertTree := (.advance 0 2 t32494)
theorem t16292_ok : checkTreeNode 12 85 8 [1,7,0,3,0,6,4,0,5,0,2] [] [] t16292 = true := by
  dsimp only [t16292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32494_ok]
  decide +kernel
def t16291 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16291_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,4,0,5,0,2] [7] [] t16291 = true := by
  decide +kernel
def t16290 : CertTree := (.conflictDup 3 5 9 11)
theorem t16290_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,4,0,5,7,2] [] [] t16290 = true := by
  decide +kernel
def t16289 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16289_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,4,7,5,0,2] [] [] t16289 = true := by
  decide +kernel
def t16288 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16288_ok : checkTreeNode 12 85 8 [1,0,0,3,6,7,4,0,5,0,2] [] [] t16288 = true := by
  decide +kernel
def t16287 : CertTree := (.dual 10002 [(531,p 0x172d492e5a0e4c8314398818c3162882),(439,p 0x172d492e4a0e447314398818c3162882),(151,p 0x2e5a9229081a318a18c40a1082),(19,p 0x2e5a9225081a318a18c40a1082),(15,p 0x2e529225081a318a18c40a1082),(19,p 0x2e529221081a318a18c40a1082),(351,p 0x5ca524421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16287_ok : checkTreeNode 12 85 8 [1,0,7,3,6,0,4,0,5,0,2] [] [] t16287 = true := by
  decide +kernel
def t16286 : CertTree := (.advance 0 2 t32493)
theorem t16286_ok : checkTreeNode 12 85 8 [1,7,0,3,6,0,4,0,5,0,2] [] [] t16286 = true := by
  dsimp only [t16286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32493_ok]
  decide +kernel
def t16285 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16285_ok : checkTreeNode 12 85 8 [1,0,0,3,6,0,4,0,5,0,2] [7] [] t16285 = true := by
  decide +kernel
def t16284 : CertTree := (.branch false t32487 [(2,t32488),(4,t32489),(5,t32490),(7,t32491),(9,t32492)])
theorem t16284_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,4,0,5,0,2] [] [] t16284 = true := by
  dsimp only [t16284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32487_ok,t32488_ok,t32489_ok,t32490_ok,t32491_ok,t32492_ok]
  decide +kernel
def t7532 : CertTree := (.branch false t16297 [(1,t16298),(2,t16299),(4,t16300),(5,t16301),(7,t16302)])
theorem t7532_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,5,6,2] [] [] t7532 = true := by
  dsimp only [t7532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16297_ok,t16298_ok,t16299_ok,t16300_ok,t16301_ok,t16302_ok]
  decide +kernel
def t7531 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7531_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,6,5,0,2] [] [] t7531 = true := by
  decide +kernel
def t7530 : CertTree := (.branch false t16291 [(1,t16292),(2,t16293),(4,t16294),(7,t16295),(9,t16296)])
theorem t7530_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,4,0,5,0,2] [] [] t7530 = true := by
  dsimp only [t7530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16291_ok,t16292_ok,t16293_ok,t16294_ok,t16295_ok,t16296_ok]
  decide +kernel
def t7529 : CertTree := (.branch false t16285 [(1,t16286),(2,t16287),(5,t16288),(7,t16289),(9,t16290)])
theorem t7529_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,4,0,5,0,2] [] [] t7529 = true := by
  dsimp only [t7529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16285_ok,t16286_ok,t16287_ok,t16288_ok,t16289_ok,t16290_ok]
  decide +kernel
def t7528 : CertTree := (.dual 10002 [(728,p 0x2e5a925cb41c99e39481ca3162882),(133,p 0x2e5a925cb41c99e394818a3122082),(464,p 0x172d4926420e3cb14a4122082),(298,p 0x2e5a921cc60a1082)] [])
theorem t7528_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,4,0,5,0,2] [] [] t7528 = true := by
  decide +kernel
def t7527 : CertTree := (.advance 0 2 t16284)
theorem t7527_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,4,0,5,0,2] [] [] t7527 = true := by
  dsimp only [t7527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16284_ok]
  decide +kernel
def t7526 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t7526_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,0,5,0,2] [6] [] t7526 = true := by
  decide +kernel
def t2927 : CertTree := (.branch false t7526 [(1,t7527),(2,t7528),(4,t7529),(5,t7530),(7,t7531),(9,t7532)])
theorem t2927_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,0,5,0,2] [] [] t2927 = true := by
  dsimp only [t2927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7526_ok,t7527_ok,t7528_ok,t7529_ok,t7530_ok,t7531_ok,t7532_ok]
  decide +kernel
end Pure12L85
