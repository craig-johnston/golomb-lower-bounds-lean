import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202339 : CertTree := (.conflictDup 1 3 7 9)
theorem t202339_ok : checkTreeNode 12 85 15 [1,7,13,3,0,2,10,14,6,5,4] [] [] t202339 = true := by
  decide +kernel
def t202338 : CertTree := (.conflictDup 2 4 4 6)
theorem t202338_ok : checkTreeNode 12 85 15 [1,7,13,3,14,2,10,0,6,5,4] [] [] t202338 = true := by
  decide +kernel
def t202337 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202337_ok : checkTreeNode 12 85 15 [1,7,13,3,0,2,10,0,6,5,4] [14] [] t202337 = true := by
  decide +kernel
def t202336 : CertTree := (.conflictDup 5 7 8 10)
theorem t202336_ok : checkTreeNode 12 85 15 [1,6,0,3,10,2,14,8,11,5,4] [] [] t202336 = true := by
  decide +kernel
def t202335 : CertTree := (.conflictDup 1 3 8 11)
theorem t202335_ok : checkTreeNode 12 85 15 [1,6,14,3,10,2,0,8,11,5,4] [] [] t202335 = true := by
  decide +kernel
def t202334 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202334_ok : checkTreeNode 12 85 15 [1,6,0,3,10,2,0,8,11,5,4] [14] [] t202334 = true := by
  decide +kernel
def t188444 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t188444_ok : checkTreeNode 12 85 14 [1,7,0,3,0,2,10,13,6,5,4] [] [] t188444 = true := by
  decide +kernel
def t188443 : CertTree := (.conflictDup 4 6 8 11)
theorem t188443_ok : checkTreeNode 12 85 14 [1,7,0,3,13,2,10,0,6,5,4] [] [] t188443 = true := by
  decide +kernel
def t188442 : CertTree := (.branch false t202337 [(4,t202338),(7,t202339)])
theorem t188442_ok : checkTreeNode 12 85 14 [1,7,13,3,0,2,10,0,6,5,4] [] [] t188442 = true := by
  dsimp only [t188442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202337_ok,t202338_ok,t202339_ok]
  decide +kernel
def t188441 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188441_ok : checkTreeNode 12 85 14 [1,7,0,3,0,2,10,0,6,5,4] [13] [] t188441 = true := by
  decide +kernel
def t188440 : CertTree := (.branch false t202334 [(2,t202335),(6,t202336)])
theorem t188440_ok : checkTreeNode 12 85 14 [1,6,0,3,10,2,0,8,11,5,4] [] [] t188440 = true := by
  dsimp only [t188440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202334_ok,t202335_ok,t202336_ok]
  decide +kernel
def t161470 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t161470_ok : checkTreeNode 12 85 13 [1,7,0,3,0,2,12,10,6,5,4] [] [] t161470 = true := by
  decide +kernel
def t161469 : CertTree := (.conflictDup 3 5 8 11)
theorem t161469_ok : checkTreeNode 12 85 13 [1,7,0,3,12,2,0,10,6,5,4] [] [] t161469 = true := by
  decide +kernel
def t161468 : CertTree := (.conflictDup 2 4 8 11)
theorem t161468_ok : checkTreeNode 12 85 13 [1,7,12,3,0,2,0,10,6,5,4] [] [] t161468 = true := by
  decide +kernel
def t161467 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161467_ok : checkTreeNode 12 85 13 [1,7,0,3,0,2,0,10,6,5,4] [12] [] t161467 = true := by
  decide +kernel
def t161466 : CertTree := (.branch false t188441 [(2,t188442),(4,t188443),(7,t188444)])
theorem t161466_ok : checkTreeNode 12 85 13 [1,7,0,3,0,2,10,0,6,5,4] [] [] t161466 = true := by
  dsimp only [t161466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188441_ok,t188442_ok,t188443_ok,t188444_ok]
  decide +kernel
def t161465 : CertTree := (.conflictDup 3 5 5 7)
theorem t161465_ok : checkTreeNode 12 85 13 [1,6,0,3,11,2,12,8,10,5,4] [] [] t161465 = true := by
  decide +kernel
def t161464 : CertTree := (.conflictDup 0 3 8 11)
theorem t161464_ok : checkTreeNode 12 85 13 [1,6,12,3,11,2,0,8,10,5,4] [] [] t161464 = true := by
  decide +kernel
def t161463 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161463_ok : checkTreeNode 12 85 13 [1,6,0,3,11,2,0,8,10,5,4] [12] [] t161463 = true := by
  decide +kernel
def t161462 : CertTree := (.advance 3 5 t188440)
theorem t161462_ok : checkTreeNode 12 85 13 [1,6,0,3,10,2,0,8,11,5,4] [] [] t161462 = true := by
  dsimp only [t161462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188440_ok]
  decide +kernel
def t161461 : CertTree := (.conflictDup 6 8 8 11)
theorem t161461_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,12,11,5,4] [] [] t161461 = true := by
  decide +kernel
def t161460 : CertTree := (.dual 25 [(1,p 0x172d0716830941442083c618830c2),(2,p 0x54841c420c24418820c2)] [])
theorem t161460_ok : checkTreeNode 12 85 13 [1,6,0,3,12,2,8,0,11,5,4] [] [] t161460 = true := by
  decide +kernel
def t161459 : CertTree := (.dual 5 [(1,p 0x26420e21061e3148),(1,p 0x4210)] [])
theorem t161459_ok : checkTreeNode 12 85 13 [1,6,12,3,0,2,8,0,11,5,4] [] [] t161459 = true := by
  decide +kernel
def t161458 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161458_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,0,11,5,4] [12] [] t161458 = true := by
  decide +kernel
def t161457 : CertTree := (.conflictDup 5 8 8 11)
theorem t161457_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,11,12,5,4] [] [] t161457 = true := by
  decide +kernel
def t161456 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t161456_ok : checkTreeNode 12 85 13 [1,6,0,3,12,2,8,11,0,5,4] [] [] t161456 = true := by
  decide +kernel
def t161455 : CertTree := (.conflictDup 0 3 6 8)
theorem t161455_ok : checkTreeNode 12 85 13 [1,6,12,3,0,2,8,11,0,5,4] [] [] t161455 = true := by
  decide +kernel
def t161454 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161454_ok : checkTreeNode 12 85 13 [1,6,0,3,0,2,8,11,0,5,4] [12] [] t161454 = true := by
  decide +kernel
def t161453 : CertTree := (.conflictDup 6 8 8 11)
theorem t161453_ok : checkTreeNode 12 85 13 [1,5,0,3,0,2,8,12,9,7,4] [] [] t161453 = true := by
  decide +kernel
def t161452 : CertTree := (.dual 10004 [(556,p 0x172d071683094144a083c718838c2),(277,p 0x4c841c420c24418820c2)] [])
theorem t161452_ok : checkTreeNode 12 85 13 [1,5,0,3,12,2,8,0,9,7,4] [] [] t161452 = true := by
  decide +kernel
def t161451 : CertTree := (.conflictDup 1 4 8 11)
theorem t161451_ok : checkTreeNode 12 85 13 [1,5,12,3,0,2,8,0,9,7,4] [] [] t161451 = true := by
  decide +kernel
def t161450 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161450_ok : checkTreeNode 12 85 13 [1,5,0,3,0,2,8,0,9,7,4] [12] [] t161450 = true := by
  decide +kernel
def t161449 : CertTree := (.conflictDup 5 8 8 10)
theorem t161449_ok : checkTreeNode 12 85 13 [1,5,0,3,0,2,8,9,12,7,4] [] [] t161449 = true := by
  decide +kernel
def t161448 : CertTree := (.conflictDup 3 6 6 8)
theorem t161448_ok : checkTreeNode 12 85 13 [1,5,0,3,12,2,8,9,0,7,4] [] [] t161448 = true := by
  decide +kernel
def t161447 : CertTree := (.conflictDup 1 3 6 8)
theorem t161447_ok : checkTreeNode 12 85 13 [1,5,12,3,0,2,8,9,0,7,4] [] [] t161447 = true := by
  decide +kernel
def t161446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161446_ok : checkTreeNode 12 85 13 [1,5,0,3,0,2,8,9,0,7,4] [12] [] t161446 = true := by
  decide +kernel
def t123227 : CertTree := (.branch false t161467 [(2,t161468),(4,t161469),(6,t161470)])
theorem t123227_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,0,10,6,5,4] [] [] t123227 = true := by
  dsimp only [t123227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161467_ok,t161468_ok,t161469_ok,t161470_ok]
  decide +kernel
def t123226 : CertTree := (.advance 5 7 t161466)
theorem t123226_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,10,0,6,5,4] [] [] t123226 = true := by
  dsimp only [t123226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161466_ok]
  decide +kernel
def t123225 : CertTree := (.conflictDup 5 8 8 11)
theorem t123225_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,11,6,10,5,4] [] [] t123225 = true := by
  decide +kernel
def t123224 : CertTree := (.conflictDup 3 6 7 9)
theorem t123224_ok : checkTreeNode 12 85 12 [1,7,0,3,11,2,0,6,10,5,4] [] [] t123224 = true := by
  decide +kernel
def t123223 : CertTree := (.conflictDup 0 3 8 11)
theorem t123223_ok : checkTreeNode 12 85 12 [1,7,11,3,0,2,0,6,10,5,4] [] [] t123223 = true := by
  decide +kernel
def t123222 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123222_ok : checkTreeNode 12 85 12 [1,7,0,3,0,2,0,6,10,5,4] [11] [] t123222 = true := by
  decide +kernel
def t123221 : CertTree := (.conflictDup 5 7 8 10)
theorem t123221_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,11,10,8,5,4] [] [] t123221 = true := by
  decide +kernel
def t123220 : CertTree := (.conflictDup 4 6 8 10)
theorem t123220_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,0,10,8,5,4] [] [] t123220 = true := by
  decide +kernel
def t123219 : CertTree := (.conflictDup 1 3 8 11)
theorem t123219_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,0,10,8,5,4] [] [] t123219 = true := by
  decide +kernel
def t123218 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123218_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,0,10,8,5,4] [11] [] t123218 = true := by
  decide +kernel
def t123217 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t123217_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,10,11,8,5,4] [] [] t123217 = true := by
  decide +kernel
def t123216 : CertTree := (.conflictDup 4 6 8 10)
theorem t123216_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,10,0,8,5,4] [] [] t123216 = true := by
  decide +kernel
def t123215 : CertTree := (.conflictDup 1 3 8 11)
theorem t123215_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,10,0,8,5,4] [] [] t123215 = true := by
  decide +kernel
def t123214 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123214_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,10,0,8,5,4] [11] [] t123214 = true := by
  decide +kernel
def t123213 : CertTree := (.conflictDup 6 8 8 11)
theorem t123213_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,11,8,10,5,4] [] [] t123213 = true := by
  decide +kernel
def t123212 : CertTree := (.branch false t161463 [(2,t161464),(6,t161465)])
theorem t123212_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,0,8,10,5,4] [] [] t123212 = true := by
  dsimp only [t123212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161463_ok,t161464_ok,t161465_ok]
  decide +kernel
def t123211 : CertTree := (.conflictDup 0 3 7 9)
theorem t123211_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,0,8,10,5,4] [] [] t123211 = true := by
  decide +kernel
def t123210 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123210_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,0,8,10,5,4] [11] [] t123210 = true := by
  decide +kernel
def t123209 : CertTree := (.conflictDup 5 8 8 11)
theorem t123209_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,10,8,11,5,4] [] [] t123209 = true := by
  decide +kernel
def t123208 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a34618830c2),(1429,p 0x94a418c6)] [])
theorem t123208_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,10,8,0,5,4] [] [] t123208 = true := by
  decide +kernel
def t123207 : CertTree := (.conflictDup 0 3 6 8)
theorem t123207_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,10,8,0,5,4] [] [] t123207 = true := by
  decide +kernel
def t123206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123206_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,10,8,0,5,4] [11] [] t123206 = true := by
  decide +kernel
def t123205 : CertTree := (.advance 4 6 t161462)
theorem t123205_ok : checkTreeNode 12 85 12 [1,6,0,3,10,2,0,8,11,5,4] [] [] t123205 = true := by
  dsimp only [t123205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161462_ok]
  decide +kernel
def t123204 : CertTree := (.conflictDup 3 5 5 7)
theorem t123204_ok : checkTreeNode 12 85 12 [1,6,0,3,10,2,11,8,0,5,4] [] [] t123204 = true := by
  decide +kernel
def t123203 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123203_ok : checkTreeNode 12 85 12 [1,6,11,3,10,2,0,8,0,5,4] [] [] t123203 = true := by
  decide +kernel
def t123202 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123202_ok : checkTreeNode 12 85 12 [1,6,0,3,10,2,0,8,0,5,4] [11] [] t123202 = true := by
  decide +kernel
def t123201 : CertTree := (.branch false t161458 [(2,t161459),(4,t161460),(7,t161461)])
theorem t123201_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,0,11,5,4] [] [] t123201 = true := by
  dsimp only [t123201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161458_ok,t161459_ok,t161460_ok,t161461_ok]
  decide +kernel
def t123200 : CertTree := (.branch false t161454 [(2,t161455),(4,t161456),(8,t161457)])
theorem t123200_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,11,0,5,4] [] [] t123200 = true := by
  dsimp only [t123200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161454_ok,t161455_ok,t161456_ok,t161457_ok]
  decide +kernel
def t123199 : CertTree := (.dual 20 [(1,p 0x5d72d0714830841442083c618830c2),(1,p 0x1754841c420c2c418820c2),(2,p 0x2a4210)] [])
theorem t123199_ok : checkTreeNode 12 85 12 [1,6,0,3,11,2,8,0,0,5,4] [] [] t123199 = true := by
  decide +kernel
def t123198 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t123198_ok : checkTreeNode 12 85 12 [1,6,11,3,0,2,8,0,0,5,4] [] [] t123198 = true := by
  decide +kernel
def t123197 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123197_ok : checkTreeNode 12 85 12 [1,6,0,3,0,2,8,0,0,5,4] [11] [] t123197 = true := by
  decide +kernel
def t123196 : CertTree := (.branch false t161450 [(2,t161451),(4,t161452),(7,t161453)])
theorem t123196_ok : checkTreeNode 12 85 12 [1,5,0,3,0,2,8,0,9,7,4] [] [] t123196 = true := by
  dsimp only [t123196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161450_ok,t161451_ok,t161452_ok,t161453_ok]
  decide +kernel
def t123195 : CertTree := (.branch false t161446 [(2,t161447),(4,t161448),(8,t161449)])
theorem t123195_ok : checkTreeNode 12 85 12 [1,5,0,3,0,2,8,9,0,7,4] [] [] t123195 = true := by
  dsimp only [t123195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161446_ok,t161447_ok,t161448_ok,t161449_ok]
  decide +kernel
def t86288 : CertTree := (.advance 8 10 t123227)
theorem t86288_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,0,10,6,5,4] [] [] t86288 = true := by
  dsimp only [t86288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123227_ok]
  decide +kernel
def t86287 : CertTree := (.advance 8 10 t123226)
theorem t86287_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,10,0,6,5,4] [] [] t86287 = true := by
  dsimp only [t86287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123226_ok]
  decide +kernel
def t86286 : CertTree := (.conflictDup 3 6 8 11)
theorem t86286_ok : checkTreeNode 12 85 11 [1,7,0,3,10,2,0,0,6,5,4] [] [] t86286 = true := by
  decide +kernel
def t86285 : CertTree := (.dual 8 [(1,p 0x5d120e61e3148),(1,p 0x4511ce61a2948)] [])
theorem t86285_ok : checkTreeNode 12 85 11 [1,7,10,3,0,2,0,0,6,5,4] [] [] t86285 = true := by
  decide +kernel
def t86284 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86284_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,0,0,6,5,4] [10] [] t86284 = true := by
  decide +kernel
def t86283 : CertTree := (.branch false t123222 [(2,t123223),(4,t123224),(6,t123225)])
theorem t86283_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,0,6,10,5,4] [] [] t86283 = true := by
  dsimp only [t86283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123222_ok,t123223_ok,t123224_ok,t123225_ok]
  decide +kernel
def t86282 : CertTree := (.dual 10002 [(500,p 0x5cb4a05a4e2d2622414834618830c2),(333,p 0x2e5a5025271e314824418820c2),(334,p 0x1729281a314824418820c2)] [])
theorem t86282_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,10,6,0,5,4] [] [] t86282 = true := by
  decide +kernel
def t86281 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2)] [])
theorem t86281_ok : checkTreeNode 12 85 11 [1,7,0,3,10,2,0,6,0,5,4] [] [] t86281 = true := by
  decide +kernel
def t86280 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t86280_ok : checkTreeNode 12 85 11 [1,7,10,3,0,2,0,6,0,5,4] [] [] t86280 = true := by
  decide +kernel
def t86279 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86279_ok : checkTreeNode 12 85 11 [1,7,0,3,0,2,0,6,0,5,4] [10] [] t86279 = true := by
  decide +kernel
def t86278 : CertTree := (.branch false t123218 [(2,t123219),(4,t123220),(6,t123221)])
theorem t86278_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,10,8,5,4] [] [] t86278 = true := by
  dsimp only [t86278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123218_ok,t123219_ok,t123220_ok,t123221_ok]
  decide +kernel
def t86277 : CertTree := (.branch false t123214 [(2,t123215),(4,t123216),(7,t123217)])
theorem t86277_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,10,0,8,5,4] [] [] t86277 = true := by
  dsimp only [t86277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123214_ok,t123215_ok,t123216_ok,t123217_ok]
  decide +kernel
def t86276 : CertTree := (.conflictDup 3 5 8 10)
theorem t86276_ok : checkTreeNode 12 85 11 [1,6,0,3,10,2,0,0,8,5,4] [] [] t86276 = true := by
  decide +kernel
def t86275 : CertTree := (.conflictDup 0 3 8 11)
theorem t86275_ok : checkTreeNode 12 85 11 [1,6,10,3,0,2,0,0,8,5,4] [] [] t86275 = true := by
  decide +kernel
def t86274 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86274_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,0,8,5,4] [10] [] t86274 = true := by
  decide +kernel
def t86273 : CertTree := (.branch false t123210 [(2,t123211),(4,t123212),(6,t123213)])
theorem t86273_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,8,10,5,4] [] [] t86273 = true := by
  dsimp only [t86273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123210_ok,t123211_ok,t123212_ok,t123213_ok]
  decide +kernel
def t86272 : CertTree := (.branch false t123206 [(2,t123207),(4,t123208),(8,t123209)])
theorem t86272_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,10,8,0,5,4] [] [] t86272 = true := by
  dsimp only [t86272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123206_ok,t123207_ok,t123208_ok,t123209_ok]
  decide +kernel
def t86271 : CertTree := (.branch false t123202 [(2,t123203),(6,t123204),(8,t123205)])
theorem t86271_ok : checkTreeNode 12 85 11 [1,6,0,3,10,2,0,8,0,5,4] [] [] t86271 = true := by
  dsimp only [t86271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123202_ok,t123203_ok,t123204_ok,t123205_ok]
  decide +kernel
def t86270 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t86270_ok : checkTreeNode 12 85 11 [1,6,10,3,0,2,0,8,0,5,4] [] [] t86270 = true := by
  decide +kernel
def t86269 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86269_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,0,8,0,5,4] [10] [] t86269 = true := by
  decide +kernel
def t86268 : CertTree := (.branch false t123197 [(2,t123198),(4,t123199),(7,t123200),(8,t123201)])
theorem t86268_ok : checkTreeNode 12 85 11 [1,6,0,3,0,2,8,0,0,5,4] [] [] t86268 = true := by
  dsimp only [t86268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123197_ok,t123198_ok,t123199_ok,t123200_ok,t123201_ok]
  decide +kernel
def t86267 : CertTree := (.conflictDup 6 8 8 11)
theorem t86267_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,10,9,8,7,4] [] [] t86267 = true := by
  decide +kernel
def t86266 : CertTree := (.conflictDup 3 6 8 10)
theorem t86266_ok : checkTreeNode 12 85 11 [1,5,0,3,10,2,0,9,8,7,4] [] [] t86266 = true := by
  decide +kernel
def t86265 : CertTree := (.conflictDup 0 4 8 11)
theorem t86265_ok : checkTreeNode 12 85 11 [1,5,10,3,0,2,0,9,8,7,4] [] [] t86265 = true := by
  decide +kernel
def t86264 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86264_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,0,9,8,7,4] [10] [] t86264 = true := by
  decide +kernel
def t86263 : CertTree := (.conflictDup 5 8 8 11)
theorem t86263_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,10,8,9,7,4] [] [] t86263 = true := by
  decide +kernel
def t86262 : CertTree := (.dual 9997 [(625,p 0xb94730839441c834618830c2),(208,p 0x992730839439c834618830c2)] [])
theorem t86262_ok : checkTreeNode 12 85 11 [1,5,0,3,10,2,0,8,9,7,4] [] [] t86262 = true := by
  decide +kernel
def t86261 : CertTree := (.conflictDup 0 3 8 10)
theorem t86261_ok : checkTreeNode 12 85 11 [1,5,10,3,0,2,0,8,9,7,4] [] [] t86261 = true := by
  decide +kernel
def t86260 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86260_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,0,8,9,7,4] [10] [] t86260 = true := by
  decide +kernel
def t86259 : CertTree := (.advance 9 11 t123196)
theorem t86259_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,8,0,9,7,4] [] [] t86259 = true := by
  dsimp only [t86259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123196_ok]
  decide +kernel
def t86258 : CertTree := (.advance 9 11 t123195)
theorem t86258_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,8,9,0,7,4] [] [] t86258 = true := by
  dsimp only [t86258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123195_ok]
  decide +kernel
def t86257 : CertTree := (.conflictDup 5 7 9 11)
theorem t86257_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,10,9,7,8,4] [] [] t86257 = true := by
  decide +kernel
def t86256 : CertTree := (.conflictDup 4 6 9 11)
theorem t86256_ok : checkTreeNode 12 85 11 [1,5,0,3,10,2,0,9,7,8,4] [] [] t86256 = true := by
  decide +kernel
def t86255 : CertTree := (.conflictDup 0 4 8 11)
theorem t86255_ok : checkTreeNode 12 85 11 [1,5,10,3,0,2,0,9,7,8,4] [] [] t86255 = true := by
  decide +kernel
def t86254 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86254_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,0,9,7,8,4] [10] [] t86254 = true := by
  decide +kernel
def t86253 : CertTree := (.conflictDup 6 8 8 11)
theorem t86253_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,9,10,7,8,4] [] [] t86253 = true := by
  decide +kernel
def t86252 : CertTree := (.conflictDup 4 6 9 11)
theorem t86252_ok : checkTreeNode 12 85 11 [1,5,0,3,10,2,9,0,7,8,4] [] [] t86252 = true := by
  decide +kernel
def t86251 : CertTree := (.conflictDup 0 4 8 11)
theorem t86251_ok : checkTreeNode 12 85 11 [1,5,10,3,0,2,9,0,7,8,4] [] [] t86251 = true := by
  decide +kernel
def t86250 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86250_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,9,0,7,8,4] [10] [] t86250 = true := by
  decide +kernel
def t86249 : CertTree := (.conflictDup 5 7 9 11)
theorem t86249_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,10,7,9,8,4] [] [] t86249 = true := by
  decide +kernel
def t86248 : CertTree := (.conflictDup 4 6 9 11)
theorem t86248_ok : checkTreeNode 12 85 11 [1,5,0,3,10,2,0,7,9,8,4] [] [] t86248 = true := by
  decide +kernel
def t86247 : CertTree := (.conflictDup 0 3 7 9)
theorem t86247_ok : checkTreeNode 12 85 11 [1,5,10,3,0,2,0,7,9,8,4] [] [] t86247 = true := by
  decide +kernel
def t86246 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86246_ok : checkTreeNode 12 85 11 [1,5,0,3,0,2,0,7,9,8,4] [10] [] t86246 = true := by
  decide +kernel
def t50433 : CertTree := (.branch false t86284 [(2,t86285),(4,t86286),(6,t86287),(7,t86288)])
theorem t50433_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,0,0,6,5,4] [] [] t50433 = true := by
  dsimp only [t50433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86284_ok,t86285_ok,t86286_ok,t86287_ok,t86288_ok]
  decide +kernel
def t50432 : CertTree := (.branch false t86279 [(2,t86280),(4,t86281),(6,t86282),(8,t86283)])
theorem t50432_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,0,6,0,5,4] [] [] t50432 = true := by
  dsimp only [t50432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86279_ok,t86280_ok,t86281_ok,t86282_ok,t86283_ok]
  decide +kernel
def t50431 : CertTree := (.branch false t86274 [(2,t86275),(4,t86276),(6,t86277),(7,t86278)])
theorem t50431_ok : checkTreeNode 12 85 10 [1,6,0,3,0,2,0,0,8,5,4] [] [] t50431 = true := by
  dsimp only [t50431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86274_ok,t86275_ok,t86276_ok,t86277_ok,t86278_ok]
  decide +kernel
def t50430 : CertTree := (.branch false t86269 [(2,t86270),(4,t86271),(6,t86272),(8,t86273)])
theorem t50430_ok : checkTreeNode 12 85 10 [1,6,0,3,0,2,0,8,0,5,4] [] [] t50430 = true := by
  dsimp only [t50430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86269_ok,t86270_ok,t86271_ok,t86272_ok,t86273_ok]
  decide +kernel
def t50429 : CertTree := (.advance 5 7 t86268)
theorem t50429_ok : checkTreeNode 12 85 10 [1,6,0,3,0,2,8,0,0,5,4] [] [] t50429 = true := by
  dsimp only [t50429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86268_ok]
  decide +kernel
def t50428 : CertTree := (.dual 10001 [(909,p 0x1324e61e39482c418820c2),(455,p 0x1120e61a314824418820c2),(454,p 0x1e39cc34629020c6)] [])
theorem t50428_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,0,9,5,6,4] [] [] t50428 = true := by
  decide +kernel
def t50427 : CertTree := (.conflictDup 5 7 8 10)
theorem t50427_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,9,0,5,6,4] [] [] t50427 = true := by
  decide +kernel
def t50426 : CertTree := (.conflictDup 4 6 8 10)
theorem t50426_ok : checkTreeNode 12 85 10 [1,7,0,3,9,2,0,0,5,6,4] [] [] t50426 = true := by
  decide +kernel
def t50425 : CertTree := (.dual 5 [(1,p 0x55120e61e3148)] [])
theorem t50425_ok : checkTreeNode 12 85 10 [1,7,9,3,0,2,0,0,5,6,4] [] [] t50425 = true := by
  decide +kernel
def t50424 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50424_ok : checkTreeNode 12 85 10 [1,7,0,3,0,2,0,0,5,6,4] [9] [] t50424 = true := by
  decide +kernel
def t50423 : CertTree := (.branch false t86264 [(2,t86265),(4,t86266),(6,t86267)])
theorem t50423_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,9,8,7,4] [] [] t50423 = true := by
  dsimp only [t50423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86264_ok,t86265_ok,t86266_ok,t86267_ok]
  decide +kernel
def t50422 : CertTree := (.conflictDup 5 7 9 11)
theorem t50422_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,9,0,8,7,4] [] [] t50422 = true := by
  decide +kernel
def t50421 : CertTree := (.conflictDup 4 6 9 11)
theorem t50421_ok : checkTreeNode 12 85 10 [1,5,0,3,9,2,0,0,8,7,4] [] [] t50421 = true := by
  decide +kernel
def t50420 : CertTree := (.conflictDup 0 3 8 10)
theorem t50420_ok : checkTreeNode 12 85 10 [1,5,9,3,0,2,0,0,8,7,4] [] [] t50420 = true := by
  decide +kernel
def t50419 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50419_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,0,8,7,4] [9] [] t50419 = true := by
  decide +kernel
def t50418 : CertTree := (.branch false t86260 [(2,t86261),(4,t86262),(6,t86263)])
theorem t50418_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,8,9,7,4] [] [] t50418 = true := by
  dsimp only [t50418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86260_ok,t86261_ok,t86262_ok,t86263_ok]
  decide +kernel
def t50417 : CertTree := (.conflictDup 5 7 9 11)
theorem t50417_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,9,8,0,7,4] [] [] t50417 = true := by
  decide +kernel
def t50416 : CertTree := (.conflictDup 4 6 9 11)
theorem t50416_ok : checkTreeNode 12 85 10 [1,5,0,3,9,2,0,8,0,7,4] [] [] t50416 = true := by
  decide +kernel
def t50415 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t50415_ok : checkTreeNode 12 85 10 [1,5,9,3,0,2,0,8,0,7,4] [] [] t50415 = true := by
  decide +kernel
def t50414 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50414_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,8,0,7,4] [9] [] t50414 = true := by
  decide +kernel
def t50413 : CertTree := (.advance 5 7 t86259)
theorem t50413_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,8,0,9,7,4] [] [] t50413 = true := by
  dsimp only [t50413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86259_ok]
  decide +kernel
def t50412 : CertTree := (.advance 5 7 t86258)
theorem t50412_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,8,9,0,7,4] [] [] t50412 = true := by
  dsimp only [t50412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86258_ok]
  decide +kernel
def t50411 : CertTree := (.conflictDup 4 6 9 11)
theorem t50411_ok : checkTreeNode 12 85 10 [1,5,0,3,9,2,8,0,0,7,4] [] [] t50411 = true := by
  decide +kernel
def t50410 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t50410_ok : checkTreeNode 12 85 10 [1,5,9,3,0,2,8,0,0,7,4] [] [] t50410 = true := by
  decide +kernel
def t50409 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t50409_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,8,0,0,7,4] [9] [] t50409 = true := by
  decide +kernel
def t50408 : CertTree := (.branch false t86254 [(2,t86255),(4,t86256),(6,t86257)])
theorem t50408_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,9,7,8,4] [] [] t50408 = true := by
  dsimp only [t50408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86254_ok,t86255_ok,t86256_ok,t86257_ok]
  decide +kernel
def t50407 : CertTree := (.branch false t86250 [(2,t86251),(4,t86252),(7,t86253)])
theorem t50407_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,9,0,7,8,4] [] [] t50407 = true := by
  dsimp only [t50407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86250_ok,t86251_ok,t86252_ok,t86253_ok]
  decide +kernel
def t50406 : CertTree := (.conflictDup 3 5 9 11)
theorem t50406_ok : checkTreeNode 12 85 10 [1,5,0,3,9,2,0,0,7,8,4] [] [] t50406 = true := by
  decide +kernel
def t50405 : CertTree := (.conflictDup 2 4 9 11)
theorem t50405_ok : checkTreeNode 12 85 10 [1,5,9,3,0,2,0,0,7,8,4] [] [] t50405 = true := by
  decide +kernel
def t50404 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50404_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,0,7,8,4] [9] [] t50404 = true := by
  decide +kernel
def t50403 : CertTree := (.branch false t86246 [(2,t86247),(4,t86248),(6,t86249)])
theorem t50403_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,7,9,8,4] [] [] t50403 = true := by
  dsimp only [t50403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86246_ok,t86247_ok,t86248_ok,t86249_ok]
  decide +kernel
def t50402 : CertTree := (.dual 10005 [(182,p 0x5cb4a05a4e2d262641483c618830c2),(182,p 0x5cb4a05a4e2d2622414834618830c2),(909,p 0x2e525025271e314824418820c2)] [])
theorem t50402_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,9,7,0,8,4] [] [] t50402 = true := by
  decide +kernel
def t50401 : CertTree := (.conflictDup 3 5 9 11)
theorem t50401_ok : checkTreeNode 12 85 10 [1,5,0,3,9,2,0,7,0,8,4] [] [] t50401 = true := by
  decide +kernel
def t50400 : CertTree := (.conflictDup 2 4 9 11)
theorem t50400_ok : checkTreeNode 12 85 10 [1,5,9,3,0,2,0,7,0,8,4] [] [] t50400 = true := by
  decide +kernel
def t50399 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50399_ok : checkTreeNode 12 85 10 [1,5,0,3,0,2,0,7,0,8,4] [9] [] t50399 = true := by
  decide +kernel
def t26247 : CertTree := (.advance 9 11 t50433)
theorem t26247_ok : checkTreeNode 12 85 9 [1,7,0,3,0,2,0,0,6,5,4] [] [] t26247 = true := by
  dsimp only [t26247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50433_ok]
  decide +kernel
def t26246 : CertTree := (.advance 9 11 t50432)
theorem t26246_ok : checkTreeNode 12 85 9 [1,7,0,3,0,2,0,6,0,5,4] [] [] t26246 = true := by
  dsimp only [t26246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50432_ok]
  decide +kernel
def t26245 : CertTree := (.advance 9 11 t50431)
theorem t26245_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,0,8,5,4] [] [] t26245 = true := by
  dsimp only [t26245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50431_ok]
  decide +kernel
def t26244 : CertTree := (.advance 9 11 t50430)
theorem t26244_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,8,0,5,4] [] [] t26244 = true := by
  dsimp only [t26244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50430_ok]
  decide +kernel
def t26243 : CertTree := (.advance 9 11 t50429)
theorem t26243_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,8,0,0,5,4] [] [] t26243 = true := by
  dsimp only [t26243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50429_ok]
  decide +kernel
def t26242 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t26242_ok : checkTreeNode 12 85 9 [1,6,0,3,8,2,0,0,0,5,4] [] [] t26242 = true := by
  decide +kernel
def t26241 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26241_ok : checkTreeNode 12 85 9 [1,6,8,3,0,2,0,0,0,5,4] [] [] t26241 = true := by
  decide +kernel
def t26240 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26240_ok : checkTreeNode 12 85 9 [1,6,0,3,0,2,0,0,0,5,4] [8] [] t26240 = true := by
  decide +kernel
def t26239 : CertTree := (.branch false t50424 [(2,t50425),(4,t50426),(6,t50427),(7,t50428)])
theorem t26239_ok : checkTreeNode 12 85 9 [1,7,0,3,0,2,0,0,5,6,4] [] [] t26239 = true := by
  dsimp only [t26239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50424_ok,t50425_ok,t50426_ok,t50427_ok,t50428_ok]
  decide +kernel
def t26238 : CertTree := (.branch false t50419 [(2,t50420),(4,t50421),(6,t50422),(7,t50423)])
theorem t26238_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,0,8,7,4] [] [] t26238 = true := by
  dsimp only [t26238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50419_ok,t50420_ok,t50421_ok,t50422_ok,t50423_ok]
  decide +kernel
def t26237 : CertTree := (.branch false t50414 [(2,t50415),(4,t50416),(6,t50417),(8,t50418)])
theorem t26237_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,8,0,7,4] [] [] t26237 = true := by
  dsimp only [t26237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50414_ok,t50415_ok,t50416_ok,t50417_ok,t50418_ok]
  decide +kernel
def t26236 : CertTree := (.branch false t50409 [(2,t50410),(4,t50411),(7,t50412),(8,t50413)])
theorem t26236_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,8,0,0,7,4] [] [] t26236 = true := by
  dsimp only [t26236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50409_ok,t50410_ok,t50411_ok,t50412_ok,t50413_ok]
  decide +kernel
def t26235 : CertTree := (.conflictDup 3 5 9 11)
theorem t26235_ok : checkTreeNode 12 85 9 [1,5,0,3,8,2,0,0,0,7,4] [] [] t26235 = true := by
  decide +kernel
def t26234 : CertTree := (.conflictDup 2 4 9 11)
theorem t26234_ok : checkTreeNode 12 85 9 [1,5,8,3,0,2,0,0,0,7,4] [] [] t26234 = true := by
  decide +kernel
def t26233 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26233_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,0,0,7,4] [8] [] t26233 = true := by
  decide +kernel
def t26232 : CertTree := (.branch false t50404 [(2,t50405),(4,t50406),(6,t50407),(7,t50408)])
theorem t26232_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,0,7,8,4] [] [] t26232 = true := by
  dsimp only [t26232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50404_ok,t50405_ok,t50406_ok,t50407_ok,t50408_ok]
  decide +kernel
def t26231 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e61e394834418820c2)] [])
theorem t26231_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,8,7,0,4] [] [] t26231 = true := by
  decide +kernel
def t26230 : CertTree := (.dual 9999 [(145,p 0x172d492e5a0e2d062641483c718838c2),(869,p 0x172d492a4a0e25061e394824418820c2),(435,p 0x172d4926420e21061e314824418820c2)] [])
theorem t26230_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,8,0,7,0,4] [] [] t26230 = true := by
  decide +kernel
def t26229 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26229_ok : checkTreeNode 12 85 9 [1,5,0,3,8,2,0,0,7,0,4] [] [] t26229 = true := by
  decide +kernel
def t26228 : CertTree := (.dual 10001 [(60,p 0x172d492e990730f1ca40e51852882942),(181,p 0x5cb524ba641cc3c72903946),(964,p 0x5cb524ba641cc3c62902946),(60,p 0x5cb524aa641cc3c62902946),(181,p 0x5cb5249a241cc3c62902946),(120,p 0x2e5a924511ce61a2948),(121,p 0x16a511447398294a)] [])
theorem t26228_ok : checkTreeNode 12 85 9 [1,5,8,3,0,2,0,0,7,0,4] [] [] t26228 = true := by
  decide +kernel
def t26227 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26227_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,0,7,0,4] [8] [] t26227 = true := by
  decide +kernel
def t26226 : CertTree := (.branch false t50399 [(2,t50400),(4,t50401),(6,t50402),(8,t50403)])
theorem t26226_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,7,0,8,4] [] [] t26226 = true := by
  dsimp only [t26226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50399_ok,t50400_ok,t50401_ok,t50402_ok,t50403_ok]
  decide +kernel
def t26225 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26225_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,7,8,0,4] [] [] t26225 = true := by
  decide +kernel
def t26224 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t26224_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,8,7,0,0,4] [] [] t26224 = true := by
  decide +kernel
def t26223 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26223_ok : checkTreeNode 12 85 9 [1,5,0,3,8,2,0,7,0,0,4] [] [] t26223 = true := by
  decide +kernel
def t26222 : CertTree := (.dual 9999 [(185,p 0x175cb4a089073111ca40c51862883142),(1296,p 0x2eb96941120e61e3148),(556,p 0xba64a50448398314a)] [])
theorem t26222_ok : checkTreeNode 12 85 9 [1,5,8,3,0,2,0,7,0,0,4] [] [] t26222 = true := by
  decide +kernel
def t26221 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26221_ok : checkTreeNode 12 85 9 [1,5,0,3,0,2,0,7,0,0,4] [8] [] t26221 = true := by
  decide +kernel
def t12957 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12957_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,7,6,5,4] [] [] t12957 = true := by
  decide +kernel
def t12956 : CertTree := (.conflictDup 5 7 9 11)
theorem t12956_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,7,0,6,5,4] [] [] t12956 = true := by
  decide +kernel
def t12955 : CertTree := (.conflictDup 4 6 9 11)
theorem t12955_ok : checkTreeNode 12 85 8 [1,0,0,3,7,2,0,0,6,5,4] [] [] t12955 = true := by
  decide +kernel
def t12954 : CertTree := (.dual 9998 [(563,p 0x5d320e61e394818a3122082),(845,p 0x5d320e61e314814a3122082),(141,p 0x2278e730d14a4122082),(352,p 0xf1ce60a1082)] [])
theorem t12954_ok : checkTreeNode 12 85 8 [1,0,7,3,0,2,0,0,6,5,4] [] [] t12954 = true := by
  decide +kernel
def t12953 : CertTree := (.advance 0 2 t26247)
theorem t12953_ok : checkTreeNode 12 85 8 [1,7,0,3,0,2,0,0,6,5,4] [] [] t12953 = true := by
  dsimp only [t12953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26247_ok]
  decide +kernel
def t12952 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12952_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,0,6,5,4] [7] [] t12952 = true := by
  decide +kernel
def t12951 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12951_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,6,7,5,4] [] [] t12951 = true := by
  decide +kernel
def t12950 : CertTree := (.conflictDup 5 7 9 11)
theorem t12950_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,7,6,0,5,4] [] [] t12950 = true := by
  decide +kernel
def t12949 : CertTree := (.conflictDup 4 6 9 11)
theorem t12949_ok : checkTreeNode 12 85 8 [1,0,0,3,7,2,0,6,0,5,4] [] [] t12949 = true := by
  decide +kernel
def t12948 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t12948_ok : checkTreeNode 12 85 8 [1,0,7,3,0,2,0,6,0,5,4] [] [] t12948 = true := by
  decide +kernel
def t12947 : CertTree := (.advance 0 2 t26246)
theorem t12947_ok : checkTreeNode 12 85 8 [1,7,0,3,0,2,0,6,0,5,4] [] [] t12947 = true := by
  dsimp only [t12947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26246_ok]
  decide +kernel
def t12946 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t12946_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,6,0,5,4] [7] [] t12946 = true := by
  decide +kernel
def t12945 : CertTree := (.dual 10000 [(1071,p 0x5ca41c4a0c3c72906922082),(358,p 0x421034629048a1082),(714,p 0x38a1082),(714,p 0xa1082)] [])
theorem t12945_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,6,0,7,5,4] [] [] t12945 = true := by
  decide +kernel
def t12944 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t12944_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,6,7,0,5,4] [] [] t12944 = true := by
  decide +kernel
def t12943 : CertTree := (.conflictDup 4 6 9 11)
theorem t12943_ok : checkTreeNode 12 85 8 [1,0,0,3,7,2,6,0,0,5,4] [] [] t12943 = true := by
  decide +kernel
def t12942 : CertTree := (.dual 10001 [(278,p 0xbae520e25061e394818a3122082),(1111,p 0xbaa4a0e21061e394814a3122082),(833,p 0x1321080a1082)] [])
theorem t12942_ok : checkTreeNode 12 85 8 [1,0,7,3,0,2,6,0,0,5,4] [] [] t12942 = true := by
  decide +kernel
def t12941 : CertTree := (.conflictDup 0 2 5 7)
theorem t12941_ok : checkTreeNode 12 85 8 [1,7,0,3,0,2,6,0,0,5,4] [] [] t12941 = true := by
  decide +kernel
def t12940 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t12940_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,6,0,0,5,4] [7] [] t12940 = true := by
  decide +kernel
def t12939 : CertTree := (.branch false t26240 [(2,t26241),(4,t26242),(6,t26243),(7,t26244),(8,t26245)])
theorem t12939_ok : checkTreeNode 12 85 8 [1,6,0,3,0,2,0,0,0,5,4] [] [] t12939 = true := by
  dsimp only [t12939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26240_ok,t26241_ok,t26242_ok,t26243_ok,t26244_ok,t26245_ok]
  decide +kernel
def t12938 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12938_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,7,5,6,4] [] [] t12938 = true := by
  decide +kernel
def t12937 : CertTree := (.dual 10000 [(1071,p 0x5ca41c4a0c3c72906922082),(358,p 0x421034629048a1082),(714,p 0x38a1082),(714,p 0xa1082)] [])
theorem t12937_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,7,0,5,6,4] [] [] t12937 = true := by
  decide +kernel
def t12936 : CertTree := (.conflictDup 3 5 9 11)
theorem t12936_ok : checkTreeNode 12 85 8 [1,0,0,3,7,2,0,0,5,6,4] [] [] t12936 = true := by
  decide +kernel
def t12935 : CertTree := (.conflictDup 2 4 9 11)
theorem t12935_ok : checkTreeNode 12 85 8 [1,0,7,3,0,2,0,0,5,6,4] [] [] t12935 = true := by
  decide +kernel
def t12934 : CertTree := (.advance 0 2 t26239)
theorem t12934_ok : checkTreeNode 12 85 8 [1,7,0,3,0,2,0,0,5,6,4] [] [] t12934 = true := by
  dsimp only [t12934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26239_ok]
  decide +kernel
def t12933 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12933_ok : checkTreeNode 12 85 8 [1,0,0,3,0,2,0,0,5,6,4] [7] [] t12933 = true := by
  decide +kernel
def t12932 : CertTree := (.branch false t26233 [(2,t26234),(4,t26235),(6,t26236),(7,t26237),(8,t26238)])
theorem t12932_ok : checkTreeNode 12 85 8 [1,5,0,3,0,2,0,0,0,7,4] [] [] t12932 = true := by
  dsimp only [t12932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26233_ok,t26234_ok,t26235_ok,t26236_ok,t26237_ok,t26238_ok]
  decide +kernel
def t12931 : CertTree := (.branch false t26227 [(2,t26228),(4,t26229),(6,t26230),(7,t26231),(9,t26232)])
theorem t12931_ok : checkTreeNode 12 85 8 [1,5,0,3,0,2,0,0,7,0,4] [] [] t12931 = true := by
  dsimp only [t12931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26227_ok,t26228_ok,t26229_ok,t26230_ok,t26231_ok,t26232_ok]
  decide +kernel
def t12930 : CertTree := (.branch false t26221 [(2,t26222),(4,t26223),(6,t26224),(8,t26225),(9,t26226)])
theorem t12930_ok : checkTreeNode 12 85 8 [1,5,0,3,0,2,0,7,0,0,4] [] [] t12930 = true := by
  dsimp only [t12930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26221_ok,t26222_ok,t26223_ok,t26224_ok,t26225_ok,t26226_ok]
  decide +kernel
def t12929 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t12929_ok : checkTreeNode 12 85 8 [1,5,0,3,0,2,7,0,0,0,4] [] [] t12929 = true := by
  decide +kernel
def t12928 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t12928_ok : checkTreeNode 12 85 8 [1,5,0,3,7,2,0,0,0,0,4] [] [] t12928 = true := by
  decide +kernel
def t12927 : CertTree := (.dual 10001 [(60,p 0x2ebae990730f1ca40e51852882942),(181,p 0xbaeba641cc3c72903946),(964,p 0xbaeba641cc3c62902946),(60,p 0xbaeaa641cc3c62902946),(181,p 0xbae9a241cc3c62902946),(120,p 0x5d74511ce61a2948),(121,p 0x174d1447398294a)] [])
theorem t12927_ok : checkTreeNode 12 85 8 [1,5,7,3,0,2,0,0,0,0,4] [] [] t12927 = true := by
  decide +kernel
def t12926 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t12926_ok : checkTreeNode 12 85 8 [1,5,0,3,0,2,0,0,0,0,4] [7] [] t12926 = true := by
  decide +kernel
def t5654 : CertTree := (.branch false t12952 [(1,t12953),(2,t12954),(4,t12955),(6,t12956),(7,t12957)])
theorem t5654_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,6,5,4] [] [] t5654 = true := by
  dsimp only [t5654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12952_ok,t12953_ok,t12954_ok,t12955_ok,t12956_ok,t12957_ok]
  decide +kernel
def t5653 : CertTree := (.branch false t12946 [(1,t12947),(2,t12948),(4,t12949),(6,t12950),(8,t12951)])
theorem t5653_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,6,0,5,4] [] [] t5653 = true := by
  dsimp only [t5653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12946_ok,t12947_ok,t12948_ok,t12949_ok,t12950_ok,t12951_ok]
  decide +kernel
def t5652 : CertTree := (.branch false t12940 [(1,t12941),(2,t12942),(4,t12943),(7,t12944),(8,t12945)])
theorem t5652_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,6,0,0,5,4] [] [] t5652 = true := by
  dsimp only [t5652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12940_ok,t12941_ok,t12942_ok,t12943_ok,t12944_ok,t12945_ok]
  decide +kernel
def t5651 : CertTree := (.conflictDup 3 5 9 11)
theorem t5651_ok : checkTreeNode 12 85 7 [1,0,0,3,6,2,0,0,0,5,4] [] [] t5651 = true := by
  decide +kernel
def t5650 : CertTree := (.conflictDup 2 4 9 11)
theorem t5650_ok : checkTreeNode 12 85 7 [1,0,6,3,0,2,0,0,0,5,4] [] [] t5650 = true := by
  decide +kernel
def t5649 : CertTree := (.advance 0 2 t12939)
theorem t5649_ok : checkTreeNode 12 85 7 [1,6,0,3,0,2,0,0,0,5,4] [] [] t5649 = true := by
  dsimp only [t5649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12939_ok]
  decide +kernel
def t5648 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5648_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,0,5,4] [6] [] t5648 = true := by
  decide +kernel
def t5647 : CertTree := (.branch false t12933 [(1,t12934),(2,t12935),(4,t12936),(6,t12937),(7,t12938)])
theorem t5647_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,5,6,4] [] [] t5647 = true := by
  dsimp only [t5647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12933_ok,t12934_ok,t12935_ok,t12936_ok,t12937_ok,t12938_ok]
  decide +kernel
def t5646 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5646_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,6,5,0,4] [] [] t5646 = true := by
  decide +kernel
def t5645 : CertTree := (.dual 10004 [(244,p 0x2e5a925cb41c5a0c4472906922082),(976,p 0x2e5a9254941c4a0c3c72906922082),(243,p 0x5ca52438a1082),(1098,p 0x294a0a1082)] [])
theorem t5645_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,6,0,5,0,4] [] [] t5645 = true := by
  decide +kernel
def t5644 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t5644_ok : checkTreeNode 12 85 7 [1,0,0,3,6,2,0,0,5,0,4] [] [] t5644 = true := by
  decide +kernel
def t5643 : CertTree := (.dual 10004 [(152,p 0x2e5a925d524e61e39481ca31a3082),(1212,p 0x2e5a925d320e61e314814a3122082),(151,p 0x2e5a9244f1ce61a314814a3122082),(152,p 0xb94a48f1ce60a1082),(606,p 0xa52839ce)] [])
theorem t5643_ok : checkTreeNode 12 85 7 [1,0,6,3,0,2,0,0,5,0,4] [] [] t5643 = true := by
  decide +kernel
def t5642 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e61e394834418820c2),(2,p 0x5294)] [])
theorem t5642_ok : checkTreeNode 12 85 7 [1,6,0,3,0,2,0,0,5,0,4] [] [] t5642 = true := by
  decide +kernel
def t5641 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5641_ok : checkTreeNode 12 85 7 [1,0,0,3,0,2,0,0,5,0,4] [6] [] t5641 = true := by
  decide +kernel
def t5640 : CertTree := (.branch false t12926 [(2,t12927),(4,t12928),(6,t12929),(7,t12930),(8,t12931),(9,t12932)])
theorem t5640_ok : checkTreeNode 12 85 7 [1,5,0,3,0,2,0,0,0,0,4] [] [] t5640 = true := by
  dsimp only [t5640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12926_ok,t12927_ok,t12928_ok,t12929_ok,t12930_ok,t12931_ok,t12932_ok]
  decide +kernel
def t2052 : CertTree := (.branch false t5648 [(1,t5649),(2,t5650),(4,t5651),(6,t5652),(7,t5653),(8,t5654)])
theorem t2052_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,0,5,4] [] [] t2052 = true := by
  dsimp only [t2052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5648_ok,t5649_ok,t5650_ok,t5651_ok,t5652_ok,t5653_ok,t5654_ok]
  decide +kernel
def t2051 : CertTree := (.branch false t5641 [(1,t5642),(2,t5643),(4,t5644),(6,t5645),(7,t5646),(9,t5647)])
theorem t2051_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,5,0,4] [] [] t2051 = true := by
  dsimp only [t2051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5641_ok,t5642_ok,t5643_ok,t5644_ok,t5645_ok,t5646_ok,t5647_ok]
  decide +kernel
def t2050 : CertTree := (.dual 10003 [(417,p 0x5d72d282e59cc44829069a3082),(833,p 0x5d72d282241cc3c62904922082),(417,p 0x294a0a1082)] [])
theorem t2050_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,5,0,0,4] [] [] t2050 = true := by
  decide +kernel
def t2049 : CertTree := (.dual 10002 [(1111,p 0x5d754941c4a0c3c72904922082),(556,p 0x5d74c841c420c3c72904922082)] [])
theorem t2049_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,5,0,0,0,4] [] [] t2049 = true := by
  decide +kernel
def t2048 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2048_ok : checkTreeNode 12 85 6 [1,0,0,3,5,2,0,0,0,0,4] [] [] t2048 = true := by
  decide +kernel
def t2047 : CertTree := (.dual 10003 [(455,p 0x5d75d320e61e394818a3122082),(454,p 0x5d75d320e61e314814a3122082),(455,p 0x5d755320e61e314814a3122082),(303,p 0x2eba2890730d14a4122082),(151,p 0xa52839ce)] [])
theorem t2047_ok : checkTreeNode 12 85 6 [1,0,5,3,0,2,0,0,0,0,4] [] [] t2047 = true := by
  decide +kernel
def t2046 : CertTree := (.advance 0 2 t5640)
theorem t2046_ok : checkTreeNode 12 85 6 [1,5,0,3,0,2,0,0,0,0,4] [] [] t2046 = true := by
  dsimp only [t2046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5640_ok]
  decide +kernel
def t2045 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t2045_ok : checkTreeNode 12 85 6 [1,0,0,3,0,2,0,0,0,0,4] [5] [] t2045 = true := by
  decide +kernel
def t585 : CertTree := (.dual 25 [(1,p 0x175d72d282e51cc44829069a2882),(2,p 0x175d72d282641cc3c62905922082),(2,p 0x17294a0a1082)] [])
theorem t585_ok : checkTreeNode 12 85 5 [1,0,0,4,0,2,0,3,0,0,0] [] [] t585 = true := by
  decide +kernel
def t584 : CertTree := (.dual 10001 [(769,p 0x175d72d282641cc44d1883122082),(385,p 0x175d72d282641cc3cd1483122082),(577,p 0x175d525282241cc34910830e1882),(192,p 0xbae4a5218a50e1882),(962,p 0x2e5294)] [])
theorem t584_ok : checkTreeNode 12 85 5 [1,0,4,0,0,2,0,3,0,0,0] [] [] t584 = true := by
  decide +kernel
def t583 : CertTree := (.dual 8 [(1,p 0x175d72d282649cc44d34418820c2),(2,p 0x2e5294),(2,p 0x5ad6)] [])
theorem t583_ok : checkTreeNode 12 85 5 [1,4,0,0,0,2,0,3,0,0,0] [] [] t583 = true := by
  decide +kernel
def t582 : CertTree := (.dual 48 [(2,p 0x2ebae5a505c939889e6962882),(1,p 0x2ebae5a504c839879a5922082),(2,p 0x2ebae5a5044839879a4922082),(3,p 0xbae5a5244739869638e1882),(1,p 0x172d4a0e738b10840a1082),(15,p 0x5ad6)] [])
theorem t582_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,3,0,0,0] [4] [] t582 = true := by
  decide +kernel
def t572 : CertTree := (.branch false t2045 [(1,t2046),(2,t2047),(4,t2048),(6,t2049),(7,t2050),(8,t2051),(9,t2052)])
theorem t572_ok : checkTreeNode 12 85 5 [1,0,0,3,0,2,0,0,0,0,4] [] [] t572 = true := by
  dsimp only [t572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2045_ok,t2046_ok,t2047_ok,t2048_ok,t2049_ok,t2050_ok,t2051_ok,t2052_ok]
  decide +kernel
end Pure12L85
