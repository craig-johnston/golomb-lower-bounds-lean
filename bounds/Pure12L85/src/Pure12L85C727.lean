import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t155656 : CertTree := (.dual 2 [(1,p 0x22420e18a50e18c4)] [])
theorem t155656_ok : checkTreeNode 12 85 12 [7,1,0,9,0,4,6,0,11,3,2] [] [] t155656 = true := by
  decide +kernel
def t155655 : CertTree := (.dual 10001 [(119,p 0x5cb4a05a4e2d262241483c718830c2),(476,p 0x5cb4a05a4e2d2622394834618820c2),(715,p 0x1725281e294824418818c2)] [])
theorem t155655_ok : checkTreeNode 12 85 12 [7,1,0,9,0,4,6,11,0,3,2] [] [] t155655 = true := by
  decide +kernel
def t155654 : CertTree := (.dual 10001 [(435,p 0x5d72d07168308414420834618828c2),(869,p 0x174c841c420c24418818c2),(435,p 0x1721080e18c4)] [])
theorem t155654_ok : checkTreeNode 12 85 12 [7,1,0,9,11,4,6,0,0,3,2] [] [] t155654 = true := by
  decide +kernel
def t155653 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t155653_ok : checkTreeNode 12 85 12 [7,1,11,9,0,4,6,0,0,3,2] [] [] t155653 = true := by
  decide +kernel
def t155652 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155652_ok : checkTreeNode 12 85 12 [7,1,0,9,0,4,6,0,0,3,2] [11] [] t155652 = true := by
  decide +kernel
def t155651 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t155651_ok : checkTreeNode 12 85 12 [7,1,0,0,6,4,0,9,11,3,2] [] [] t155651 = true := by
  decide +kernel
def t155650 : CertTree := (.dual 10004 [(435,p 0x5cb4a05a4e2d261692913c718830c2),(435,p 0xb96940d24418818c2),(869,p 0x94a448e18c4)] [])
theorem t155650_ok : checkTreeNode 12 85 12 [7,1,0,0,6,4,11,9,0,3,2] [] [] t155650 = true := by
  decide +kernel
def t155649 : CertTree := (.dual 10002 [(204,p 0x5cb4a0b96730939441c83c718830c2),(204,p 0x5cb4a0890730839439c834618820c2),(1021,p 0x2e5a5044839839ca24418818c2)] [])
theorem t155649_ok : checkTreeNode 12 85 12 [7,1,0,11,6,4,0,9,0,3,2] [] [] t155649 = true := by
  decide +kernel
def t155648 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t155648_ok : checkTreeNode 12 85 12 [7,1,11,0,6,4,0,9,0,3,2] [] [] t155648 = true := by
  decide +kernel
def t155647 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155647_ok : checkTreeNode 12 85 12 [7,1,0,0,6,4,0,9,0,3,2] [11] [] t155647 = true := by
  decide +kernel
def t115587 : CertTree := (.branch false t155652 [(2,t155653),(4,t155654),(7,t155655),(8,t155656)])
theorem t115587_ok : checkTreeNode 12 85 11 [7,1,0,9,0,4,6,0,0,3,2] [] [] t115587 = true := by
  dsimp only [t115587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155652_ok,t155653_ok,t155654_ok,t155655_ok,t155656_ok]
  decide +kernel
def t115586 : CertTree := (.branch false t155647 [(2,t155648),(3,t155649),(6,t155650),(8,t155651)])
theorem t115586_ok : checkTreeNode 12 85 11 [7,1,0,0,6,4,0,9,0,3,2] [] [] t115586 = true := by
  dsimp only [t115586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155647_ok,t155648_ok,t155649_ok,t155650_ok,t155651_ok]
  decide +kernel
def t115585 : CertTree := (.conflictDup 5 7 8 10)
theorem t115585_ok : checkTreeNode 12 85 11 [7,1,0,6,0,4,9,0,10,3,2] [] [] t115585 = true := by
  decide +kernel
def t115584 : CertTree := (.dual 10004 [(390,p 0x5cb4a05a4e2d2622414834618828c2),(129,p 0x172d281e39482c518820c2),(650,p 0x172d281e314824418820c2),(130,p 0x1729281e314824418820c2)] [])
theorem t115584_ok : checkTreeNode 12 85 11 [7,1,0,6,0,4,9,10,0,3,2] [] [] t115584 = true := by
  decide +kernel
def t115583 : CertTree := (.dual 10004 [(444,p 0x5d72d0716830841442083c718830c2),(223,p 0x5d72d07168308414420834618828c2),(666,p 0x1721080e18c4)] [])
theorem t115583_ok : checkTreeNode 12 85 11 [7,1,0,6,10,4,9,0,0,3,2] [] [] t115583 = true := by
  decide +kernel
def t115582 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t115582_ok : checkTreeNode 12 85 11 [7,1,10,6,0,4,9,0,0,3,2] [] [] t115582 = true := by
  decide +kernel
def t115581 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115581_ok : checkTreeNode 12 85 11 [7,1,0,6,0,4,9,0,0,3,2] [10] [] t115581 = true := by
  decide +kernel
def t76307 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t76307_ok : checkTreeNode 12 85 10 [7,1,0,0,0,4,6,0,9,3,2] [] [] t76307 = true := by
  decide +kernel
def t76306 : CertTree := (.dual 10002 [(431,p 0xb96940b49c5a4c45134618828c2),(86,p 0xb96940b49c5a4c44f24418820c2),(949,p 0x2e4a503cb24418818c2)] [])
theorem t76306_ok : checkTreeNode 12 85 10 [7,1,0,0,0,4,6,9,0,3,2] [] [] t76306 = true := by
  decide +kernel
def t76305 : CertTree := (.dual 10000 [(3333,p 0x5d1210710830b1c318818c2),(3334,p 0x2108)] [])
theorem t76305_ok : checkTreeNode 12 85 10 [7,1,0,0,9,4,6,0,0,3,2] [] [] t76305 = true := by
  decide +kernel
def t76304 : CertTree := (.advance 5 7 t115587)
theorem t76304_ok : checkTreeNode 12 85 10 [7,1,0,9,0,4,6,0,0,3,2] [] [] t76304 = true := by
  dsimp only [t76304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115587_ok]
  decide +kernel
def t76303 : CertTree := (.conflictDup 1 3 5 7)
theorem t76303_ok : checkTreeNode 12 85 10 [7,1,9,0,0,4,6,0,0,3,2] [] [] t76303 = true := by
  decide +kernel
def t76302 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t76302_ok : checkTreeNode 12 85 10 [7,1,0,0,0,4,6,0,0,3,2] [9] [] t76302 = true := by
  decide +kernel
def t76301 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t76301_ok : checkTreeNode 12 85 10 [7,1,0,0,6,4,0,0,9,3,2] [] [] t76301 = true := by
  decide +kernel
def t76300 : CertTree := (.advance 4 6 t115586)
theorem t76300_ok : checkTreeNode 12 85 10 [7,1,0,0,6,4,0,9,0,3,2] [] [] t76300 = true := by
  dsimp only [t76300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115586_ok]
  decide +kernel
def t76299 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t76299_ok : checkTreeNode 12 85 10 [7,1,0,0,6,4,9,0,0,3,2] [] [] t76299 = true := by
  decide +kernel
def t76298 : CertTree := (.dual 9999 [(476,p 0xbae890730839439c834618828c2),(2381,p 0x1744f1ce60e18c4),(1905,p 0x2239ce)] [])
theorem t76298_ok : checkTreeNode 12 85 10 [7,1,0,9,6,4,0,0,0,3,2] [] [] t76298 = true := by
  decide +kernel
def t76297 : CertTree := (.conflictDup 1 3 4 6)
theorem t76297_ok : checkTreeNode 12 85 10 [7,1,9,0,6,4,0,0,0,3,2] [] [] t76297 = true := by
  decide +kernel
def t76296 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t76296_ok : checkTreeNode 12 85 10 [7,1,0,0,6,4,0,0,0,3,2] [9] [] t76296 = true := by
  decide +kernel
def t76295 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e314824418818c2),(1428,p 0x89e39cc18a50e18c4)] [])
theorem t76295_ok : checkTreeNode 12 85 10 [7,1,0,6,0,4,0,0,9,3,2] [] [] t76295 = true := by
  decide +kernel
def t76294 : CertTree := (.dual 4999 [(185,p 0xb9694172ce622414834618828c2),(93,p 0xb96941120e61e39482c518820c2),(370,p 0xb96941120e61e314824418820c2)] [])
theorem t76294_ok : checkTreeNode 12 85 10 [7,1,0,6,0,4,0,9,0,3,2] [] [] t76294 = true := by
  decide +kernel
def t76293 : CertTree := (.branch false t115581 [(2,t115582),(4,t115583),(7,t115584),(8,t115585)])
theorem t76293_ok : checkTreeNode 12 85 10 [7,1,0,6,0,4,9,0,0,3,2] [] [] t76293 = true := by
  dsimp only [t76293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115581_ok,t115582_ok,t115583_ok,t115584_ok,t115585_ok]
  decide +kernel
def t76292 : CertTree := (.dual 10004 [(417,p 0xbaeb96730839441c834618830c2),(208,p 0xbae890730739439c82c518820c2),(417,p 0x5d744839839ca24418820c2),(416,p 0x1744f1ce60e18c4)] [])
theorem t76292_ok : checkTreeNode 12 85 10 [7,1,0,6,9,4,0,0,0,3,2] [] [] t76292 = true := by
  decide +kernel
def t76291 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t76291_ok : checkTreeNode 12 85 10 [7,1,9,6,0,4,0,0,0,3,2] [] [] t76291 = true := by
  decide +kernel
def t76290 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76290_ok : checkTreeNode 12 85 10 [7,1,0,6,0,4,0,0,0,3,2] [9] [] t76290 = true := by
  decide +kernel
def t41148 : CertTree := (.branch false t76302 [(2,t76303),(3,t76304),(4,t76305),(7,t76306),(8,t76307)])
theorem t41148_ok : checkTreeNode 12 85 9 [7,1,0,0,0,4,6,0,0,3,2] [] [] t41148 = true := by
  dsimp only [t41148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76302_ok,t76303_ok,t76304_ok,t76305_ok,t76306_ok,t76307_ok]
  decide +kernel
def t41147 : CertTree := (.branch false t76296 [(2,t76297),(3,t76298),(6,t76299),(7,t76300),(8,t76301)])
theorem t41147_ok : checkTreeNode 12 85 9 [7,1,0,0,6,4,0,0,0,3,2] [] [] t41147 = true := by
  dsimp only [t41147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76296_ok,t76297_ok,t76298_ok,t76299_ok,t76300_ok,t76301_ok]
  decide +kernel
def t41146 : CertTree := (.branch false t76290 [(2,t76291),(4,t76292),(6,t76293),(7,t76294),(8,t76295)])
theorem t41146_ok : checkTreeNode 12 85 9 [7,1,0,6,0,4,0,0,0,3,2] [] [] t41146 = true := by
  dsimp only [t41146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76290_ok,t76291_ok,t76292_ok,t76293_ok,t76294_ok,t76295_ok]
  decide +kernel
def t20232 : CertTree := (.conflictDup 5 7 8 10)
theorem t20232_ok : checkTreeNode 12 85 8 [0,1,0,0,0,4,6,0,7,3,2] [] [] t20232 = true := by
  decide +kernel
def t20231 : CertTree := (.dual 5 [(1,p 0x5ca4a079a4883107),(2,p 0x3)] [])
theorem t20231_ok : checkTreeNode 12 85 8 [0,1,0,0,0,4,6,7,0,3,2] [] [] t20231 = true := by
  decide +kernel
def t20230 : CertTree := (.dual 5 [(1,p 0xbaa420e21061a4883107),(2,p 0x3)] [])
theorem t20230_ok : checkTreeNode 12 85 8 [0,1,0,0,7,4,6,0,0,3,2] [] [] t20230 = true := by
  decide +kernel
def t20229 : CertTree := (.dual 5 [(1,p 0x1754841c420c3c62904883107),(2,p 0x3)] [])
theorem t20229_ok : checkTreeNode 12 85 8 [0,1,0,7,0,4,6,0,0,3,2] [] [] t20229 = true := by
  decide +kernel
def t20228 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f18830a410b),(1,p 0x175c941c420c3cd1483084109),(2,p 0x175c841c420c3cd1083084109),(3,p 0x1744841c68a4207),(1,p 0x84205884205),(15,p 0x3)] [])
theorem t20228_ok : checkTreeNode 12 85 8 [0,1,7,0,0,4,6,0,0,3,2] [] [] t20228 = true := by
  decide +kernel
def t20227 : CertTree := (.advance 0 2 t41148)
theorem t20227_ok : checkTreeNode 12 85 8 [7,1,0,0,0,4,6,0,0,3,2] [] [] t20227 = true := by
  dsimp only [t20227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41148_ok]
  decide +kernel
def t20226 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e68a310b),(1,p 0x2eb92838841879a5883109),(2,p 0x2eb90838841879a4883109),(3,p 0x1744841c6963863107),(1,p 0x84205884205),(15,p 0x3)] [])
theorem t20226_ok : checkTreeNode 12 85 8 [0,1,0,0,0,4,6,0,0,3,2] [7] [] t20226 = true := by
  decide +kernel
def t20225 : CertTree := (.conflictDup 4 6 8 10)
theorem t20225_ok : checkTreeNode 12 85 8 [0,1,0,0,6,4,0,0,7,3,2] [] [] t20225 = true := by
  decide +kernel
def t20224 : CertTree := (.dual 5 [(1,p 0x1729282241cc1ce51a4883107),(2,p 0x3)] [])
theorem t20224_ok : checkTreeNode 12 85 8 [0,1,0,0,6,4,0,7,0,3,2] [] [] t20224 = true := by
  decide +kernel
def t20223 : CertTree := (.dual 5 [(1,p 0xbaa420e21061a4883107),(2,p 0x3)] [])
theorem t20223_ok : checkTreeNode 12 85 8 [0,1,0,0,6,4,7,0,0,3,2] [] [] t20223 = true := by
  decide +kernel
def t20222 : CertTree := (.dual 5 [(1,p 0xbaa89073073944883107),(2,p 0x3)] [])
theorem t20222_ok : checkTreeNode 12 85 8 [0,1,0,7,6,4,0,0,0,3,2] [] [] t20222 = true := by
  decide +kernel
def t20221 : CertTree := (.dual 48 [(2,p 0x175d724e610728f18830a410b),(1,p 0x175d320e60e728d1483084109),(2,p 0x175d120e60e728d1083084109),(3,p 0x174511ce60a4207),(1,p 0x111ce7084205),(15,p 0x3)] [])
theorem t20221_ok : checkTreeNode 12 85 8 [0,1,7,0,6,4,0,0,0,3,2] [] [] t20221 = true := by
  decide +kernel
def t20220 : CertTree := (.advance 0 2 t41147)
theorem t20220_ok : checkTreeNode 12 85 8 [7,1,0,0,6,4,0,0,0,3,2] [] [] t20220 = true := by
  dsimp only [t20220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41147_ok]
  decide +kernel
def t20219 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e68a310b),(1,p 0x2eba641cc1ce51a5883109),(2,p 0x2eba241cc1ce51a4883109),(3,p 0x174511ce6163863107),(1,p 0x111ce7084205),(15,p 0x3)] [])
theorem t20219_ok : checkTreeNode 12 85 8 [0,1,0,0,6,4,0,0,0,3,2] [7] [] t20219 = true := by
  decide +kernel
def t20218 : CertTree := (.dual 5 [(1,p 0xaa241cc3c62904883107),(2,p 0x3)] [])
theorem t20218_ok : checkTreeNode 12 85 8 [0,1,0,6,0,4,0,0,7,3,2] [] [] t20218 = true := by
  decide +kernel
def t20217 : CertTree := (.dual 5 [(1,p 0x1729282241cc3c62904883107),(2,p 0x3)] [])
theorem t20217_ok : checkTreeNode 12 85 8 [0,1,0,6,0,4,0,7,0,3,2] [] [] t20217 = true := by
  decide +kernel
def t20216 : CertTree := (.dual 5 [(1,p 0x1754841c420c3c62904883107),(2,p 0x3)] [])
theorem t20216_ok : checkTreeNode 12 85 8 [0,1,0,6,0,4,7,0,0,3,2] [] [] t20216 = true := by
  decide +kernel
def t20215 : CertTree := (.dual 5 [(1,p 0xbaa89073073944883107),(2,p 0x3)] [])
theorem t20215_ok : checkTreeNode 12 85 8 [0,1,0,6,7,4,0,0,0,3,2] [] [] t20215 = true := by
  decide +kernel
def t20214 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a30a510b),(1,p 0xbae990730f18a40a5189),(2,p 0x5d744839878c5209),(3,p 0x5d144739868a5207),(1,p 0x111ce70a5285),(15,p 0x3)] [])
theorem t20214_ok : checkTreeNode 12 85 8 [0,1,7,6,0,4,0,0,0,3,2] [] [] t20214 = true := by
  decide +kernel
def t20213 : CertTree := (.advance 0 2 t41146)
theorem t20213_ok : checkTreeNode 12 85 8 [7,1,0,6,0,4,0,0,0,3,2] [] [] t20213 = true := by
  dsimp only [t20213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41146_ok]
  decide +kernel
def t20212 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44729068a310b),(1,p 0x2eba641cc3c62905883109),(2,p 0x2eba241cc3c62904883109),(3,p 0x2e8a239cc3452903863107),(1,p 0x111ce70a5285),(15,p 0x3)] [])
theorem t20212_ok : checkTreeNode 12 85 8 [0,1,0,6,0,4,0,0,0,3,2] [7] [] t20212 = true := by
  decide +kernel
def t9195 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t9195_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,0,0,3,2] [6] [] t9195 = true := by
  decide +kernel
def t9194 : CertTree := (.dual 9 [(1,p 0x1744839879a4883109),(1,p 0x114473986963863107),(1,p 0x44739c5884205)] [])
theorem t9194_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,0,6,3,2] [] [] t9194 = true := by
  decide +kernel
def t9193 : CertTree := (.dual 9997 [(208,p 0x2e5a505cb3988a268c310d),(417,p 0x2e5a5044839879a4883109),(833,p 0x2e5a5044839879a4883107),(417,p 0x3c73986923863105)] [])
theorem t9193_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,6,0,3,2] [] [] t9193 = true := by
  decide +kernel
def t9192 : CertTree := (.branch false t20226 [(0,t20227),(2,t20228),(3,t20229),(4,t20230),(7,t20231),(8,t20232)])
theorem t9192_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,6,0,0,3,2] [] [] t9192 = true := by
  dsimp only [t9192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20226_ok,t20227_ok,t20228_ok,t20229_ok,t20230_ok,t20231_ok,t20232_ok]
  decide +kernel
def t9191 : CertTree := (.branch false t20219 [(0,t20220),(2,t20221),(3,t20222),(6,t20223),(7,t20224),(8,t20225)])
theorem t9191_ok : checkTreeNode 12 85 7 [0,1,0,0,6,4,0,0,0,3,2] [] [] t9191 = true := by
  dsimp only [t9191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20219_ok,t20220_ok,t20221_ok,t20222_ok,t20223_ok,t20224_ok,t20225_ok]
  decide +kernel
def t9190 : CertTree := (.branch false t20212 [(0,t20213),(2,t20214),(4,t20215),(6,t20216),(7,t20217),(8,t20218)])
theorem t9190_ok : checkTreeNode 12 85 7 [0,1,0,6,0,4,0,0,0,3,2] [] [] t9190 = true := by
  dsimp only [t9190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20212_ok,t20213_ok,t20214_ok,t20215_ok,t20216_ok,t20217_ok,t20218_ok]
  decide +kernel
end Pure12L85
