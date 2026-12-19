import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230266 : CertTree := (.conflictDup 2 6 6 10)
theorem t230266_ok : checkTreeNode 11 72 18 [6,2,17,1,10,3,15,7,5,4] [] [] t230266 = true := by
  decide +kernel
def t230265 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230265_ok : checkTreeNode 11 72 18 [6,2,0,1,10,3,15,7,5,4] [17] [] t230265 = true := by
  decide +kernel
def t229665 : CertTree := (.branch false t230265 [(2,t230266)])
theorem t229665_ok : checkTreeNode 11 72 17 [6,2,0,1,10,3,15,7,5,4] [] [] t229665 = true := by
  dsimp only [t229665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230265_ok,t230266_ok]
  decide +kernel
def t228147 : CertTree := (.advance 7 10 t229665)
theorem t228147_ok : checkTreeNode 11 72 16 [6,2,0,1,10,3,15,7,5,4] [] [] t228147 = true := by
  dsimp only [t228147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229665_ok]
  decide +kernel
def t228146 : CertTree := (.conflictDup 2 4 7 10)
theorem t228146_ok : checkTreeNode 11 72 16 [6,2,15,1,10,3,0,7,5,4] [] [] t228146 = true := by
  decide +kernel
def t228145 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t228145_ok : checkTreeNode 11 72 16 [6,2,0,1,10,3,0,7,5,4] [15] [] t228145 = true := by
  decide +kernel
def t225141 : CertTree := (.branch false t228145 [(2,t228146),(6,t228147)])
theorem t225141_ok : checkTreeNode 11 72 15 [6,2,0,1,10,3,0,7,5,4] [] [] t225141 = true := by
  dsimp only [t225141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228145_ok,t228146_ok,t228147_ok]
  decide +kernel
def t218628 : CertTree := (.advance 3 6 t225141)
theorem t218628_ok : checkTreeNode 11 72 14 [6,2,0,1,10,3,0,7,5,4] [] [] t218628 = true := by
  dsimp only [t218628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225141_ok]
  decide +kernel
def t204614 : CertTree := (.advance 4 6 t218628)
theorem t204614_ok : checkTreeNode 11 72 13 [6,2,0,1,10,3,0,7,5,4] [] [] t204614 = true := by
  dsimp only [t204614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218628_ok]
  decide +kernel
def t179310 : CertTree := (.advance 7 9 t204614)
theorem t179310_ok : checkTreeNode 11 72 12 [6,2,0,1,10,3,0,7,5,4] [] [] t179310 = true := by
  dsimp only [t179310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204614_ok]
  decide +kernel
def t179309 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179309_ok : checkTreeNode 11 72 12 [6,2,0,1,0,3,7,11,5,4] [] [] t179309 = true := by
  decide +kernel
def t179308 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34618820c2)] [])
theorem t179308_ok : checkTreeNode 11 72 12 [6,2,0,1,11,3,7,0,5,4] [] [] t179308 = true := by
  decide +kernel
def t179307 : CertTree := (.dual 10 [(1,p 0xa94838a41878e520628c3144),(1,p 0x4210)] [])
theorem t179307_ok : checkTreeNode 11 72 12 [6,2,11,1,0,3,7,0,5,4] [] [] t179307 = true := by
  decide +kernel
def t179306 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t179306_ok : checkTreeNode 11 72 12 [6,2,0,1,0,3,7,0,5,4] [11] [] t179306 = true := by
  decide +kernel
def t145490 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145490_ok : checkTreeNode 11 72 11 [6,2,0,1,0,3,10,7,5,4] [] [] t145490 = true := by
  decide +kernel
def t145489 : CertTree := (.advance 3 5 t179310)
theorem t145489_ok : checkTreeNode 11 72 11 [6,2,0,1,10,3,0,7,5,4] [] [] t145489 = true := by
  dsimp only [t145489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179310_ok]
  decide +kernel
def t145488 : CertTree := (.conflictDup 1 3 7 9)
theorem t145488_ok : checkTreeNode 11 72 11 [6,2,10,1,0,3,0,7,5,4] [] [] t145488 = true := by
  decide +kernel
def t145487 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145487_ok : checkTreeNode 11 72 11 [6,2,0,1,0,3,0,7,5,4] [10] [] t145487 = true := by
  decide +kernel
def t145486 : CertTree := (.branch false t179306 [(2,t179307),(4,t179308),(7,t179309)])
theorem t145486_ok : checkTreeNode 11 72 11 [6,2,0,1,0,3,7,0,5,4] [] [] t145486 = true := by
  dsimp only [t145486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179306_ok,t179307_ok,t179308_ok,t179309_ok]
  decide +kernel
def t145485 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t145485_ok : checkTreeNode 11 72 11 [5,2,0,1,0,3,6,10,8,4] [] [] t145485 = true := by
  decide +kernel
def t145484 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t145484_ok : checkTreeNode 11 72 11 [5,2,0,1,10,3,6,0,8,4] [] [] t145484 = true := by
  decide +kernel
def t145483 : CertTree := (.conflictDup 1 3 8 10)
theorem t145483_ok : checkTreeNode 11 72 11 [5,2,10,1,0,3,6,0,8,4] [] [] t145483 = true := by
  decide +kernel
def t145482 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t145482_ok : checkTreeNode 11 72 11 [5,2,0,1,0,3,6,0,8,4] [10] [] t145482 = true := by
  decide +kernel
def t145481 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145481_ok : checkTreeNode 11 72 11 [6,2,0,1,0,3,10,7,4,5] [] [] t145481 = true := by
  decide +kernel
def t145480 : CertTree := (.conflictDup 3 5 7 9)
theorem t145480_ok : checkTreeNode 11 72 11 [6,2,0,1,10,3,0,7,4,5] [] [] t145480 = true := by
  decide +kernel
def t145479 : CertTree := (.conflictDup 2 4 7 9)
theorem t145479_ok : checkTreeNode 11 72 11 [6,2,10,1,0,3,0,7,4,5] [] [] t145479 = true := by
  decide +kernel
def t145478 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145478_ok : checkTreeNode 11 72 11 [6,2,0,1,0,3,0,7,4,5] [10] [] t145478 = true := by
  decide +kernel
def t106311 : CertTree := (.branch false t145487 [(2,t145488),(4,t145489),(6,t145490)])
theorem t106311_ok : checkTreeNode 11 72 10 [6,2,0,1,0,3,0,7,5,4] [] [] t106311 = true := by
  dsimp only [t106311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145487_ok,t145488_ok,t145489_ok,t145490_ok]
  decide +kernel
def t106310 : CertTree := (.advance 5 7 t145486)
theorem t106310_ok : checkTreeNode 11 72 10 [6,2,0,1,0,3,7,0,5,4] [] [] t106310 = true := by
  dsimp only [t106310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145486_ok]
  decide +kernel
def t106309 : CertTree := (.conflictDup 5 7 7 9)
theorem t106309_ok : checkTreeNode 11 72 10 [6,2,0,1,0,3,9,5,7,4] [] [] t106309 = true := by
  decide +kernel
def t106308 : CertTree := (.conflictDup 4 6 7 9)
theorem t106308_ok : checkTreeNode 11 72 10 [6,2,0,1,9,3,0,5,7,4] [] [] t106308 = true := by
  decide +kernel
def t106307 : CertTree := (.conflictDup 1 3 8 10)
theorem t106307_ok : checkTreeNode 11 72 10 [6,2,9,1,0,3,0,5,7,4] [] [] t106307 = true := by
  decide +kernel
def t106306 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106306_ok : checkTreeNode 11 72 10 [6,2,0,1,0,3,0,5,7,4] [9] [] t106306 = true := by
  decide +kernel
def t106305 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106305_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,9,8,6,4] [] [] t106305 = true := by
  decide +kernel
def t106304 : CertTree := (.conflictDup 3 5 8 10)
theorem t106304_ok : checkTreeNode 11 72 10 [5,2,0,1,9,3,0,8,6,4] [] [] t106304 = true := by
  decide +kernel
def t106303 : CertTree := (.conflictDup 2 4 8 10)
theorem t106303_ok : checkTreeNode 11 72 10 [5,2,9,1,0,3,0,8,6,4] [] [] t106303 = true := by
  decide +kernel
def t106302 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106302_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,0,8,6,4] [9] [] t106302 = true := by
  decide +kernel
def t106301 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106301_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,8,9,6,4] [] [] t106301 = true := by
  decide +kernel
def t106300 : CertTree := (.conflictDup 3 5 8 10)
theorem t106300_ok : checkTreeNode 11 72 10 [5,2,0,1,9,3,8,0,6,4] [] [] t106300 = true := by
  decide +kernel
def t106299 : CertTree := (.conflictDup 2 4 8 10)
theorem t106299_ok : checkTreeNode 11 72 10 [5,2,9,1,0,3,8,0,6,4] [] [] t106299 = true := by
  decide +kernel
def t106298 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106298_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,8,0,6,4] [9] [] t106298 = true := by
  decide +kernel
def t106297 : CertTree := (.conflictDup 5 7 8 10)
theorem t106297_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,9,6,8,4] [] [] t106297 = true := by
  decide +kernel
def t106296 : CertTree := (.conflictDup 4 6 8 10)
theorem t106296_ok : checkTreeNode 11 72 10 [5,2,0,1,9,3,0,6,8,4] [] [] t106296 = true := by
  decide +kernel
def t106295 : CertTree := (.conflictDup 1 4 8 10)
theorem t106295_ok : checkTreeNode 11 72 10 [5,2,9,1,0,3,0,6,8,4] [] [] t106295 = true := by
  decide +kernel
def t106294 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106294_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,0,6,8,4] [9] [] t106294 = true := by
  decide +kernel
def t106293 : CertTree := (.branch false t145482 [(2,t145483),(4,t145484),(7,t145485)])
theorem t106293_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,6,0,8,4] [] [] t106293 = true := by
  dsimp only [t106293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145482_ok,t145483_ok,t145484_ok,t145485_ok]
  decide +kernel
def t106292 : CertTree := (.branch false t145478 [(2,t145479),(4,t145480),(6,t145481)])
theorem t106292_ok : checkTreeNode 11 72 10 [6,2,0,1,0,3,0,7,4,5] [] [] t106292 = true := by
  dsimp only [t106292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145478_ok,t145479_ok,t145480_ok,t145481_ok]
  decide +kernel
def t106291 : CertTree := (.conflictDup 5 7 7 9)
theorem t106291_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,9,8,4,6] [] [] t106291 = true := by
  decide +kernel
def t106290 : CertTree := (.conflictDup 3 5 8 10)
theorem t106290_ok : checkTreeNode 11 72 10 [5,2,0,1,9,3,0,8,4,6] [] [] t106290 = true := by
  decide +kernel
def t106289 : CertTree := (.conflictDup 2 4 8 10)
theorem t106289_ok : checkTreeNode 11 72 10 [5,2,9,1,0,3,0,8,4,6] [] [] t106289 = true := by
  decide +kernel
def t106288 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106288_ok : checkTreeNode 11 72 10 [5,2,0,1,0,3,0,8,4,6] [9] [] t106288 = true := by
  decide +kernel
def t106287 : CertTree := (.conflictDup 5 7 8 10)
theorem t106287_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,9,8,7,5] [] [] t106287 = true := by
  decide +kernel
def t106286 : CertTree := (.conflictDup 4 6 8 10)
theorem t106286_ok : checkTreeNode 11 72 10 [4,2,0,1,9,3,0,8,7,5] [] [] t106286 = true := by
  decide +kernel
def t106285 : CertTree := (.conflictDup 1 4 8 10)
theorem t106285_ok : checkTreeNode 11 72 10 [4,2,9,1,0,3,0,8,7,5] [] [] t106285 = true := by
  decide +kernel
def t106284 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106284_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,0,8,7,5] [9] [] t106284 = true := by
  decide +kernel
def t106283 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106283_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,8,9,7,5] [] [] t106283 = true := by
  decide +kernel
def t106282 : CertTree := (.conflictDup 4 6 8 10)
theorem t106282_ok : checkTreeNode 11 72 10 [4,2,0,1,9,3,8,0,7,5] [] [] t106282 = true := by
  decide +kernel
def t106281 : CertTree := (.conflictDup 1 4 8 10)
theorem t106281_ok : checkTreeNode 11 72 10 [4,2,9,1,0,3,8,0,7,5] [] [] t106281 = true := by
  decide +kernel
def t106280 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106280_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,8,0,7,5] [9] [] t106280 = true := by
  decide +kernel
def t106279 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106279_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,9,7,8,5] [] [] t106279 = true := by
  decide +kernel
def t106278 : CertTree := (.conflictDup 3 6 8 10)
theorem t106278_ok : checkTreeNode 11 72 10 [4,2,0,1,9,3,0,7,8,5] [] [] t106278 = true := by
  decide +kernel
def t106277 : CertTree := (.conflictDup 0 3 7 9)
theorem t106277_ok : checkTreeNode 11 72 10 [4,2,9,1,0,3,0,7,8,5] [] [] t106277 = true := by
  decide +kernel
def t106276 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106276_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,0,7,8,5] [9] [] t106276 = true := by
  decide +kernel
def t106275 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106275_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,7,9,8,5] [] [] t106275 = true := by
  decide +kernel
def t106274 : CertTree := (.conflictDup 3 6 8 10)
theorem t106274_ok : checkTreeNode 11 72 10 [4,2,0,1,9,3,7,0,8,5] [] [] t106274 = true := by
  decide +kernel
def t106273 : CertTree := (.conflictDup 2 4 5 7)
theorem t106273_ok : checkTreeNode 11 72 10 [4,2,9,1,0,3,7,0,8,5] [] [] t106273 = true := by
  decide +kernel
def t106272 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106272_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,7,0,8,5] [9] [] t106272 = true := by
  decide +kernel
def t106271 : CertTree := (.conflictDup 5 7 8 10)
theorem t106271_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,9,8,5,7] [] [] t106271 = true := by
  decide +kernel
def t106270 : CertTree := (.conflictDup 4 6 8 10)
theorem t106270_ok : checkTreeNode 11 72 10 [4,2,0,1,9,3,0,8,5,7] [] [] t106270 = true := by
  decide +kernel
def t106269 : CertTree := (.conflictDup 1 4 8 10)
theorem t106269_ok : checkTreeNode 11 72 10 [4,2,9,1,0,3,0,8,5,7] [] [] t106269 = true := by
  decide +kernel
def t106268 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106268_ok : checkTreeNode 11 72 10 [4,2,0,1,0,3,0,8,5,7] [9] [] t106268 = true := by
  decide +kernel
def t67044 : CertTree := (.advance 8 10 t106311)
theorem t67044_ok : checkTreeNode 11 72 9 [6,2,0,1,0,3,0,7,5,4] [] [] t67044 = true := by
  dsimp only [t67044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106311_ok]
  decide +kernel
def t67043 : CertTree := (.advance 8 10 t106310)
theorem t67043_ok : checkTreeNode 11 72 9 [6,2,0,1,0,3,7,0,5,4] [] [] t67043 = true := by
  dsimp only [t67043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106310_ok]
  decide +kernel
def t67042 : CertTree := (.branch false t106306 [(2,t106307),(4,t106308),(6,t106309)])
theorem t67042_ok : checkTreeNode 11 72 9 [6,2,0,1,0,3,0,5,7,4] [] [] t67042 = true := by
  dsimp only [t67042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106306_ok,t106307_ok,t106308_ok,t106309_ok]
  decide +kernel
def t67041 : CertTree := (.branch false t106302 [(2,t106303),(4,t106304),(6,t106305)])
theorem t67041_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,8,6,4] [] [] t67041 = true := by
  dsimp only [t67041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106302_ok,t106303_ok,t106304_ok,t106305_ok]
  decide +kernel
def t67040 : CertTree := (.branch false t106298 [(2,t106299),(4,t106300),(7,t106301)])
theorem t67040_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,8,0,6,4] [] [] t67040 = true := by
  dsimp only [t67040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106298_ok,t106299_ok,t106300_ok,t106301_ok]
  decide +kernel
def t67039 : CertTree := (.dual 10000 [(909,p 0x2a990730739439c834618828c2),(3636,p 0x2239ce),(910,p 0x4210)] [])
theorem t67039_ok : checkTreeNode 11 72 9 [5,2,0,1,8,3,0,0,6,4] [] [] t67039 = true := by
  decide +kernel
def t67038 : CertTree := (.conflictDup 1 3 8 10)
theorem t67038_ok : checkTreeNode 11 72 9 [5,2,8,1,0,3,0,0,6,4] [] [] t67038 = true := by
  decide +kernel
def t67037 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67037_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,0,6,4] [8] [] t67037 = true := by
  decide +kernel
def t67036 : CertTree := (.branch false t106294 [(2,t106295),(4,t106296),(6,t106297)])
theorem t67036_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,6,8,4] [] [] t67036 = true := by
  dsimp only [t67036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106294_ok,t106295_ok,t106296_ok,t106297_ok]
  decide +kernel
def t67035 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67035_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,8,6,0,4] [] [] t67035 = true := by
  decide +kernel
def t67034 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t67034_ok : checkTreeNode 11 72 9 [5,2,0,1,8,3,0,6,0,4] [] [] t67034 = true := by
  decide +kernel
def t67033 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67033_ok : checkTreeNode 11 72 9 [5,2,8,1,0,3,0,6,0,4] [] [] t67033 = true := by
  decide +kernel
def t67032 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67032_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,6,0,4] [8] [] t67032 = true := by
  decide +kernel
def t67031 : CertTree := (.advance 5 7 t106293)
theorem t67031_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,6,0,8,4] [] [] t67031 = true := by
  dsimp only [t67031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106293_ok]
  decide +kernel
def t67030 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67030_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,6,8,0,4] [] [] t67030 = true := by
  decide +kernel
def t67029 : CertTree := (.conflictDup 3 5 5 7)
theorem t67029_ok : checkTreeNode 11 72 9 [5,2,0,1,8,3,6,0,0,4] [] [] t67029 = true := by
  decide +kernel
def t67028 : CertTree := (.conflictDup 2 4 5 7)
theorem t67028_ok : checkTreeNode 11 72 9 [5,2,8,1,0,3,6,0,0,4] [] [] t67028 = true := by
  decide +kernel
def t67027 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67027_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,6,0,0,4] [8] [] t67027 = true := by
  decide +kernel
def t67026 : CertTree := (.advance 8 10 t106292)
theorem t67026_ok : checkTreeNode 11 72 9 [6,2,0,1,0,3,0,7,4,5] [] [] t67026 = true := by
  dsimp only [t67026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106292_ok]
  decide +kernel
def t67025 : CertTree := (.branch false t106288 [(2,t106289),(4,t106290),(6,t106291)])
theorem t67025_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,8,4,6] [] [] t67025 = true := by
  dsimp only [t67025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106288_ok,t106289_ok,t106290_ok,t106291_ok]
  decide +kernel
def t67024 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67024_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,8,0,4,6] [] [] t67024 = true := by
  decide +kernel
def t67023 : CertTree := (.dual 2 [(1,p 0x133c739820c6)] [])
theorem t67023_ok : checkTreeNode 11 72 9 [5,2,0,1,8,3,0,0,4,6] [] [] t67023 = true := by
  decide +kernel
def t67022 : CertTree := (.conflictDup 1 3 8 10)
theorem t67022_ok : checkTreeNode 11 72 9 [5,2,8,1,0,3,0,0,4,6] [] [] t67022 = true := by
  decide +kernel
def t67021 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67021_ok : checkTreeNode 11 72 9 [5,2,0,1,0,3,0,0,4,6] [8] [] t67021 = true := by
  decide +kernel
def t67020 : CertTree := (.branch false t106284 [(2,t106285),(4,t106286),(6,t106287)])
theorem t67020_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,8,7,5] [] [] t67020 = true := by
  dsimp only [t67020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106284_ok,t106285_ok,t106286_ok,t106287_ok]
  decide +kernel
def t67019 : CertTree := (.branch false t106280 [(2,t106281),(4,t106282),(7,t106283)])
theorem t67019_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,8,0,7,5] [] [] t67019 = true := by
  dsimp only [t67019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106280_ok,t106281_ok,t106282_ok,t106283_ok]
  decide +kernel
def t67018 : CertTree := (.conflictDup 3 6 8 10)
theorem t67018_ok : checkTreeNode 11 72 9 [4,2,0,1,8,3,0,0,7,5] [] [] t67018 = true := by
  decide +kernel
def t67017 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67017_ok : checkTreeNode 11 72 9 [4,2,8,1,0,3,0,0,7,5] [] [] t67017 = true := by
  decide +kernel
def t67016 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67016_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,0,7,5] [8] [] t67016 = true := by
  decide +kernel
def t67015 : CertTree := (.branch false t106276 [(2,t106277),(4,t106278),(6,t106279)])
theorem t67015_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,7,8,5] [] [] t67015 = true := by
  dsimp only [t67015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106276_ok,t106277_ok,t106278_ok,t106279_ok]
  decide +kernel
def t67014 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67014_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,8,7,0,5] [] [] t67014 = true := by
  decide +kernel
def t67013 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t67013_ok : checkTreeNode 11 72 9 [4,2,0,1,8,3,0,7,0,5] [] [] t67013 = true := by
  decide +kernel
def t67012 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t67012_ok : checkTreeNode 11 72 9 [4,2,8,1,0,3,0,7,0,5] [] [] t67012 = true := by
  decide +kernel
def t67011 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67011_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,7,0,5] [8] [] t67011 = true := by
  decide +kernel
def t67010 : CertTree := (.branch false t106272 [(2,t106273),(4,t106274),(7,t106275)])
theorem t67010_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,7,0,8,5] [] [] t67010 = true := by
  dsimp only [t67010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106272_ok,t106273_ok,t106274_ok,t106275_ok]
  decide +kernel
def t67009 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67009_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,7,8,0,5] [] [] t67009 = true := by
  decide +kernel
def t67008 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67008_ok : checkTreeNode 11 72 9 [4,2,0,1,8,3,7,0,0,5] [] [] t67008 = true := by
  decide +kernel
def t67007 : CertTree := (.conflictDup 1 3 5 7)
theorem t67007_ok : checkTreeNode 11 72 9 [4,2,8,1,0,3,7,0,0,5] [] [] t67007 = true := by
  decide +kernel
def t67006 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67006_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,7,0,0,5] [8] [] t67006 = true := by
  decide +kernel
def t67005 : CertTree := (.branch false t106268 [(2,t106269),(4,t106270),(6,t106271)])
theorem t67005_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,8,5,7] [] [] t67005 = true := by
  dsimp only [t67005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106268_ok,t106269_ok,t106270_ok,t106271_ok]
  decide +kernel
def t67004 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t67004_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,8,0,5,7] [] [] t67004 = true := by
  decide +kernel
def t67003 : CertTree := (.conflictDup 3 6 8 10)
theorem t67003_ok : checkTreeNode 11 72 9 [4,2,0,1,8,3,0,0,5,7] [] [] t67003 = true := by
  decide +kernel
def t67002 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t67002_ok : checkTreeNode 11 72 9 [4,2,8,1,0,3,0,0,5,7] [] [] t67002 = true := by
  decide +kernel
def t67001 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67001_ok : checkTreeNode 11 72 9 [4,2,0,1,0,3,0,0,5,7] [8] [] t67001 = true := by
  decide +kernel
def t35560 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t35560_ok : checkTreeNode 11 72 8 [0,2,0,1,0,3,7,6,5,4] [] [] t35560 = true := by
  decide +kernel
def t35559 : CertTree := (.conflictDup 3 6 7 9)
theorem t35559_ok : checkTreeNode 11 72 8 [0,2,0,1,7,3,0,6,5,4] [] [] t35559 = true := by
  decide +kernel
def t35558 : CertTree := (.conflictDup 1 3 8 10)
theorem t35558_ok : checkTreeNode 11 72 8 [0,2,7,1,0,3,0,6,5,4] [] [] t35558 = true := by
  decide +kernel
def t35557 : CertTree := (.conflictDup 0 2 8 10)
theorem t35557_ok : checkTreeNode 11 72 8 [7,2,0,1,0,3,0,6,5,4] [] [] t35557 = true := by
  decide +kernel
def t35556 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t35556_ok : checkTreeNode 11 72 8 [0,2,0,1,0,3,0,6,5,4] [7] [] t35556 = true := by
  decide +kernel
def t35555 : CertTree := (.advance 0 2 t67044)
theorem t35555_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,7,5,4] [] [] t35555 = true := by
  dsimp only [t35555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67044_ok]
  decide +kernel
def t35554 : CertTree := (.advance 0 2 t67043)
theorem t35554_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,7,0,5,4] [] [] t35554 = true := by
  dsimp only [t35554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67043_ok]
  decide +kernel
def t35553 : CertTree := (.conflictDup 0 2 3 5)
theorem t35553_ok : checkTreeNode 11 72 8 [6,2,0,1,7,3,0,0,5,4] [] [] t35553 = true := by
  decide +kernel
def t35552 : CertTree := (.conflictDup 1 3 8 10)
theorem t35552_ok : checkTreeNode 11 72 8 [6,2,7,1,0,3,0,0,5,4] [] [] t35552 = true := by
  decide +kernel
def t35551 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35551_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,0,5,4] [7] [] t35551 = true := by
  decide +kernel
def t35550 : CertTree := (.advance 0 2 t67042)
theorem t35550_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,5,7,4] [] [] t35550 = true := by
  dsimp only [t35550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67042_ok]
  decide +kernel
def t35549 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35549_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,7,5,0,4] [] [] t35549 = true := by
  decide +kernel
def t35548 : CertTree := (.conflictDup 0 2 3 5)
theorem t35548_ok : checkTreeNode 11 72 8 [6,2,0,1,7,3,0,5,0,4] [] [] t35548 = true := by
  decide +kernel
def t35547 : CertTree := (.conflictDup 0 2 2 4)
theorem t35547_ok : checkTreeNode 11 72 8 [6,2,7,1,0,3,0,5,0,4] [] [] t35547 = true := by
  decide +kernel
def t35546 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35546_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,5,0,4] [7] [] t35546 = true := by
  decide +kernel
def t35545 : CertTree := (.branch false t67037 [(2,t67038),(4,t67039),(6,t67040),(7,t67041)])
theorem t35545_ok : checkTreeNode 11 72 8 [5,2,0,1,0,3,0,0,6,4] [] [] t35545 = true := by
  dsimp only [t35545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67037_ok,t67038_ok,t67039_ok,t67040_ok,t67041_ok]
  decide +kernel
def t35544 : CertTree := (.branch false t67032 [(2,t67033),(4,t67034),(6,t67035),(8,t67036)])
theorem t35544_ok : checkTreeNode 11 72 8 [5,2,0,1,0,3,0,6,0,4] [] [] t35544 = true := by
  dsimp only [t35544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67032_ok,t67033_ok,t67034_ok,t67035_ok,t67036_ok]
  decide +kernel
def t35543 : CertTree := (.branch false t67027 [(2,t67028),(4,t67029),(7,t67030),(8,t67031)])
theorem t35543_ok : checkTreeNode 11 72 8 [5,2,0,1,0,3,6,0,0,4] [] [] t35543 = true := by
  dsimp only [t35543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67027_ok,t67028_ok,t67029_ok,t67030_ok,t67031_ok]
  decide +kernel
def t35542 : CertTree := (.advance 0 2 t67026)
theorem t35542_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,7,4,5] [] [] t35542 = true := by
  dsimp only [t35542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67026_ok]
  decide +kernel
def t35541 : CertTree := (.dual 10001 [(417,p 0x2a520e25061e394834518828c2),(833,p 0x2a520e25061e39482c418820c2)] [])
theorem t35541_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,7,0,4,5] [] [] t35541 = true := by
  decide +kernel
def t35540 : CertTree := (.conflictDup 0 2 3 5)
theorem t35540_ok : checkTreeNode 11 72 8 [6,2,0,1,7,3,0,0,4,5] [] [] t35540 = true := by
  decide +kernel
def t35539 : CertTree := (.conflictDup 1 3 8 10)
theorem t35539_ok : checkTreeNode 11 72 8 [6,2,7,1,0,3,0,0,4,5] [] [] t35539 = true := by
  decide +kernel
def t35538 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35538_ok : checkTreeNode 11 72 8 [6,2,0,1,0,3,0,0,4,5] [7] [] t35538 = true := by
  decide +kernel
def t35537 : CertTree := (.branch false t67021 [(2,t67022),(4,t67023),(6,t67024),(7,t67025)])
theorem t35537_ok : checkTreeNode 11 72 8 [5,2,0,1,0,3,0,0,4,6] [] [] t35537 = true := by
  dsimp only [t35537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67021_ok,t67022_ok,t67023_ok,t67024_ok,t67025_ok]
  decide +kernel
def t35536 : CertTree := (.branch false t67016 [(2,t67017),(4,t67018),(6,t67019),(7,t67020)])
theorem t35536_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,0,7,5] [] [] t35536 = true := by
  dsimp only [t35536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67016_ok,t67017_ok,t67018_ok,t67019_ok,t67020_ok]
  decide +kernel
def t35535 : CertTree := (.branch false t67011 [(2,t67012),(4,t67013),(6,t67014),(8,t67015)])
theorem t35535_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,7,0,5] [] [] t35535 = true := by
  dsimp only [t35535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67011_ok,t67012_ok,t67013_ok,t67014_ok,t67015_ok]
  decide +kernel
def t35534 : CertTree := (.branch false t67006 [(2,t67007),(4,t67008),(7,t67009),(8,t67010)])
theorem t35534_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,7,0,0,5] [] [] t35534 = true := by
  dsimp only [t35534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67006_ok,t67007_ok,t67008_ok,t67009_ok,t67010_ok]
  decide +kernel
def t35533 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t35533_ok : checkTreeNode 11 72 8 [4,2,0,1,7,3,0,0,0,5] [] [] t35533 = true := by
  decide +kernel
def t35532 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t35532_ok : checkTreeNode 11 72 8 [4,2,7,1,0,3,0,0,0,5] [] [] t35532 = true := by
  decide +kernel
def t35531 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35531_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,0,0,5] [7] [] t35531 = true := by
  decide +kernel
def t35530 : CertTree := (.branch false t67001 [(2,t67002),(4,t67003),(6,t67004),(7,t67005)])
theorem t35530_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,0,5,7] [] [] t35530 = true := by
  dsimp only [t35530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67001_ok,t67002_ok,t67003_ok,t67004_ok,t67005_ok]
  decide +kernel
def t35529 : CertTree := (.dual 50 [(1,p 0x15294914a41528e622414834618830c2),(1,p 0x15294914a41528e622414834518828c2),(1,p 0x15294914a41524e622414834518828c2),(3,p 0x15294914a41320e61a314824418820c2)] [])
theorem t35529_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,7,5,0] [] [] t35529 = true := by
  decide +kernel
def t35528 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35528_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,7,0,5,0] [] [] t35528 = true := by
  decide +kernel
def t35527 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35527_ok : checkTreeNode 11 72 8 [4,2,0,1,7,3,0,0,5,0] [] [] t35527 = true := by
  decide +kernel
def t35526 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35526_ok : checkTreeNode 11 72 8 [4,2,7,1,0,3,0,0,5,0] [] [] t35526 = true := by
  decide +kernel
def t35525 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35525_ok : checkTreeNode 11 72 8 [4,2,0,1,0,3,0,0,5,0] [7] [] t35525 = true := by
  decide +kernel
def t16014 : CertTree := (.branch false t35556 [(0,t35557),(2,t35558),(4,t35559),(6,t35560)])
theorem t16014_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,6,5,4] [] [] t16014 = true := by
  dsimp only [t16014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35556_ok,t35557_ok,t35558_ok,t35559_ok,t35560_ok]
  decide +kernel
def t16013 : CertTree := (.conflictDup 5 7 8 10)
theorem t16013_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,6,0,5,4] [] [] t16013 = true := by
  decide +kernel
def t16012 : CertTree := (.conflictDup 4 6 8 10)
theorem t16012_ok : checkTreeNode 11 72 7 [0,2,0,1,6,3,0,0,5,4] [] [] t16012 = true := by
  decide +kernel
def t16011 : CertTree := (.conflictDup 1 4 8 10)
theorem t16011_ok : checkTreeNode 11 72 7 [0,2,6,1,0,3,0,0,5,4] [] [] t16011 = true := by
  decide +kernel
def t16010 : CertTree := (.branch false t35551 [(2,t35552),(4,t35553),(6,t35554),(7,t35555)])
theorem t16010_ok : checkTreeNode 11 72 7 [6,2,0,1,0,3,0,0,5,4] [] [] t16010 = true := by
  dsimp only [t16010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35551_ok,t35552_ok,t35553_ok,t35554_ok,t35555_ok]
  decide +kernel
def t16009 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16009_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,0,5,4] [6] [] t16009 = true := by
  decide +kernel
def t16008 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16008_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,5,6,4] [] [] t16008 = true := by
  decide +kernel
def t16007 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t16007_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,6,5,0,4] [] [] t16007 = true := by
  decide +kernel
def t16006 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16006_ok : checkTreeNode 11 72 7 [0,2,0,1,6,3,0,5,0,4] [] [] t16006 = true := by
  decide +kernel
def t16005 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16005_ok : checkTreeNode 11 72 7 [0,2,6,1,0,3,0,5,0,4] [] [] t16005 = true := by
  decide +kernel
def t16004 : CertTree := (.branch false t35546 [(2,t35547),(4,t35548),(6,t35549),(8,t35550)])
theorem t16004_ok : checkTreeNode 11 72 7 [6,2,0,1,0,3,0,5,0,4] [] [] t16004 = true := by
  dsimp only [t16004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35546_ok,t35547_ok,t35548_ok,t35549_ok,t35550_ok]
  decide +kernel
def t16003 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16003_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,5,0,4] [6] [] t16003 = true := by
  decide +kernel
def t16002 : CertTree := (.advance 0 2 t35545)
theorem t16002_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,0,6,4] [] [] t16002 = true := by
  dsimp only [t16002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35545_ok]
  decide +kernel
def t16001 : CertTree := (.advance 0 2 t35544)
theorem t16001_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,6,0,4] [] [] t16001 = true := by
  dsimp only [t16001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35544_ok]
  decide +kernel
def t16000 : CertTree := (.advance 0 2 t35543)
theorem t16000_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,6,0,0,4] [] [] t16000 = true := by
  dsimp only [t16000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35543_ok]
  decide +kernel
def t15999 : CertTree := (.conflictDup 0 2 3 5)
theorem t15999_ok : checkTreeNode 11 72 7 [5,2,0,1,6,3,0,0,0,4] [] [] t15999 = true := by
  decide +kernel
def t15998 : CertTree := (.conflictDup 0 2 2 4)
theorem t15998_ok : checkTreeNode 11 72 7 [5,2,6,1,0,3,0,0,0,4] [] [] t15998 = true := by
  decide +kernel
def t15997 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t15997_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,0,0,4] [6] [] t15997 = true := by
  decide +kernel
def t15996 : CertTree := (.dual 10 [(1,p 0x2a51cc3c729068c3109)] [])
theorem t15996_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,6,4,5] [] [] t15996 = true := by
  decide +kernel
def t15995 : CertTree := (.conflictDup 5 7 8 10)
theorem t15995_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,6,0,4,5] [] [] t15995 = true := by
  decide +kernel
def t15994 : CertTree := (.conflictDup 4 6 8 10)
theorem t15994_ok : checkTreeNode 11 72 7 [0,2,0,1,6,3,0,0,4,5] [] [] t15994 = true := by
  decide +kernel
def t15993 : CertTree := (.conflictDup 1 4 8 10)
theorem t15993_ok : checkTreeNode 11 72 7 [0,2,6,1,0,3,0,0,4,5] [] [] t15993 = true := by
  decide +kernel
def t15992 : CertTree := (.branch false t35538 [(2,t35539),(4,t35540),(6,t35541),(7,t35542)])
theorem t15992_ok : checkTreeNode 11 72 7 [6,2,0,1,0,3,0,0,4,5] [] [] t15992 = true := by
  dsimp only [t15992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35538_ok,t35539_ok,t35540_ok,t35541_ok,t35542_ok]
  decide +kernel
def t15991 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t15991_ok : checkTreeNode 11 72 7 [0,2,0,1,0,3,0,0,4,5] [6] [] t15991 = true := by
  decide +kernel
def t15990 : CertTree := (.advance 0 2 t35537)
theorem t15990_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,0,4,6] [] [] t15990 = true := by
  dsimp only [t15990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35537_ok]
  decide +kernel
def t15989 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t15989_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,6,4,0] [] [] t15989 = true := by
  decide +kernel
def t15988 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t15988_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,6,0,4,0] [] [] t15988 = true := by
  decide +kernel
def t15987 : CertTree := (.conflictDup 0 2 3 5)
theorem t15987_ok : checkTreeNode 11 72 7 [5,2,0,1,6,3,0,0,4,0] [] [] t15987 = true := by
  decide +kernel
def t15986 : CertTree := (.conflictDup 0 2 2 4)
theorem t15986_ok : checkTreeNode 11 72 7 [5,2,6,1,0,3,0,0,4,0] [] [] t15986 = true := by
  decide +kernel
def t15985 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t15985_ok : checkTreeNode 11 72 7 [5,2,0,1,0,3,0,0,4,0] [6] [] t15985 = true := by
  decide +kernel
def t15984 : CertTree := (.branch false t35531 [(2,t35532),(4,t35533),(6,t35534),(7,t35535),(8,t35536)])
theorem t15984_ok : checkTreeNode 11 72 7 [4,2,0,1,0,3,0,0,0,5] [] [] t15984 = true := by
  dsimp only [t15984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35531_ok,t35532_ok,t35533_ok,t35534_ok,t35535_ok,t35536_ok]
  decide +kernel
def t15983 : CertTree := (.branch false t35525 [(2,t35526),(4,t35527),(6,t35528),(7,t35529),(9,t35530)])
theorem t15983_ok : checkTreeNode 11 72 7 [4,2,0,1,0,3,0,0,5,0] [] [] t15983 = true := by
  dsimp only [t15983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35525_ok,t35526_ok,t35527_ok,t35528_ok,t35529_ok,t35530_ok]
  decide +kernel
def t5509 : CertTree := (.branch false t16009 [(0,t16010),(2,t16011),(4,t16012),(6,t16013),(7,t16014)])
theorem t5509_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,0,5,4] [] [] t5509 = true := by
  dsimp only [t5509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16009_ok,t16010_ok,t16011_ok,t16012_ok,t16013_ok,t16014_ok]
  decide +kernel
def t5508 : CertTree := (.branch false t16003 [(0,t16004),(2,t16005),(4,t16006),(6,t16007),(8,t16008)])
theorem t5508_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,5,0,4] [] [] t5508 = true := by
  dsimp only [t5508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16003_ok,t16004_ok,t16005_ok,t16006_ok,t16007_ok,t16008_ok]
  decide +kernel
def t5507 : CertTree := (.dual 8 [(1,p 0x1554a41c4a0c3c729058a3109),(1,p 0x129485)] [])
theorem t5507_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,5,0,0,4] [] [] t5507 = true := by
  decide +kernel
def t5506 : CertTree := (.dual 9999 [(571,p 0x1555528e614728739068c310d),(858,p 0xaaa78e73073943863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t5506_ok : checkTreeNode 11 72 6 [0,2,0,1,5,3,0,0,0,4] [] [] t5506 = true := by
  decide +kernel
def t5505 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5505_ok : checkTreeNode 11 72 6 [0,2,5,1,0,3,0,0,0,4] [] [] t5505 = true := by
  decide +kernel
def t5504 : CertTree := (.branch false t15997 [(2,t15998),(4,t15999),(6,t16000),(7,t16001),(8,t16002)])
theorem t5504_ok : checkTreeNode 11 72 6 [5,2,0,1,0,3,0,0,0,4] [] [] t5504 = true := by
  dsimp only [t5504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15997_ok,t15998_ok,t15999_ok,t16000_ok,t16001_ok,t16002_ok]
  decide +kernel
def t5503 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t5503_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,0,0,4] [5] [] t5503 = true := by
  decide +kernel
def t5502 : CertTree := (.branch false t15991 [(0,t15992),(2,t15993),(4,t15994),(6,t15995),(7,t15996)])
theorem t5502_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,0,4,5] [] [] t5502 = true := by
  dsimp only [t5502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15991_ok,t15992_ok,t15993_ok,t15994_ok,t15995_ok,t15996_ok]
  decide +kernel
def t5501 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5501_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,5,4,0] [] [] t5501 = true := by
  decide +kernel
def t5500 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5500_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,5,0,4,0] [] [] t5500 = true := by
  decide +kernel
def t5499 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5499_ok : checkTreeNode 11 72 6 [0,2,0,1,5,3,0,0,4,0] [] [] t5499 = true := by
  decide +kernel
def t5498 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5498_ok : checkTreeNode 11 72 6 [0,2,5,1,0,3,0,0,4,0] [] [] t5498 = true := by
  decide +kernel
def t5497 : CertTree := (.branch false t15985 [(2,t15986),(4,t15987),(6,t15988),(7,t15989),(9,t15990)])
theorem t5497_ok : checkTreeNode 11 72 6 [5,2,0,1,0,3,0,0,4,0] [] [] t5497 = true := by
  dsimp only [t5497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15985_ok,t15986_ok,t15987_ok,t15988_ok,t15989_ok,t15990_ok]
  decide +kernel
def t5496 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5496_ok : checkTreeNode 11 72 6 [0,2,0,1,0,3,0,0,4,0] [5] [] t5496 = true := by
  decide +kernel
def t5495 : CertTree := (.advance 0 2 t15984)
theorem t5495_ok : checkTreeNode 11 72 6 [4,2,0,1,0,3,0,0,0,5] [] [] t5495 = true := by
  dsimp only [t5495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15984_ok]
  decide +kernel
def t5494 : CertTree := (.advance 0 2 t15983)
theorem t5494_ok : checkTreeNode 11 72 6 [4,2,0,1,0,3,0,0,5,0] [] [] t5494 = true := by
  dsimp only [t5494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15983_ok]
  decide +kernel
def t5493 : CertTree := (.dual 10000 [(227,p 0x2aa94941528e622414834618830c2),(455,p 0x2aa94941528e622394834518828c2),(454,p 0x2aa94941320e61a314824418820c2),(2273,p 0x2a4a52),(2955,p 0x5294)] [])
theorem t5493_ok : checkTreeNode 11 72 6 [4,2,0,1,0,3,0,5,0,0] [] [] t5493 = true := by
  decide +kernel
def t5492 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e25061e39482c518820c2),(666,p 0x2aaaa520e21061e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t5492_ok : checkTreeNode 11 72 6 [4,2,0,1,0,3,5,0,0,0] [] [] t5492 = true := by
  decide +kernel
def t5491 : CertTree := (.conflictDup 0 2 3 5)
theorem t5491_ok : checkTreeNode 11 72 6 [4,2,0,1,5,3,0,0,0,0] [] [] t5491 = true := by
  decide +kernel
def t5490 : CertTree := (.conflictDup 0 2 2 4)
theorem t5490_ok : checkTreeNode 11 72 6 [4,2,5,1,0,3,0,0,0,0] [] [] t5490 = true := by
  decide +kernel
def t5489 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t5489_ok : checkTreeNode 11 72 6 [4,2,0,1,0,3,0,0,0,0] [5] [] t5489 = true := by
  decide +kernel
def t1473 : CertTree := (.branch false t5503 [(0,t5504),(2,t5505),(4,t5506),(6,t5507),(7,t5508),(8,t5509)])
theorem t1473_ok : checkTreeNode 11 72 5 [0,2,0,1,0,3,0,0,0,4] [] [] t1473 = true := by
  dsimp only [t1473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5503_ok,t5504_ok,t5505_ok,t5506_ok,t5507_ok,t5508_ok,t5509_ok]
  decide +kernel
def t1472 : CertTree := (.branch false t5496 [(0,t5497),(2,t5498),(4,t5499),(6,t5500),(7,t5501),(9,t5502)])
theorem t1472_ok : checkTreeNode 11 72 5 [0,2,0,1,0,3,0,0,4,0] [] [] t1472 = true := by
  dsimp only [t1472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5496_ok,t5497_ok,t5498_ok,t5499_ok,t5500_ok,t5501_ok,t5502_ok]
  decide +kernel
def t1471 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1471_ok : checkTreeNode 11 72 5 [0,2,0,1,0,3,0,4,0,0] [] [] t1471 = true := by
  decide +kernel
def t1470 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1470_ok : checkTreeNode 11 72 5 [0,2,0,1,0,3,4,0,0,0] [] [] t1470 = true := by
  decide +kernel
def t1469 : CertTree := (.dual 30 [(1,p 0x55555528e610728739068a310b),(2,p 0x2aaaaa9073073945883109),(2,p 0x155553c73983863107),(1,p 0x1529290e7385),(9,p 0x14a503)] [])
theorem t1469_ok : checkTreeNode 11 72 5 [0,2,0,1,4,3,0,0,0,0] [] [] t1469 = true := by
  decide +kernel
def t1468 : CertTree := (.dual 30 [(1,p 0x55555528e622394818a30a510b),(2,p 0x2aaaaa90730f18a40a5189),(2,p 0x155553c739868a5207),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t1468_ok : checkTreeNode 11 72 5 [0,2,4,1,0,3,0,0,0,0] [] [] t1468 = true := by
  decide +kernel
def t1467 : CertTree := (.branch false t5489 [(2,t5490),(4,t5491),(6,t5492),(7,t5493),(8,t5494),(9,t5495)])
theorem t1467_ok : checkTreeNode 11 72 5 [4,2,0,1,0,3,0,0,0,0] [] [] t1467 = true := by
  dsimp only [t1467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5489_ok,t5490_ok,t5491_ok,t5492_ok,t5493_ok,t5494_ok,t5495_ok]
  decide +kernel
def t1466 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc44729068a310b),(2,p 0xaaaaaa41cc3c62905883109),(2,p 0xaaaa9e39cc3452903863107),(1,p 0x2a52521ce70a5285),(9,p 0x14a503)] [])
theorem t1466_ok : checkTreeNode 11 72 5 [0,2,0,1,0,3,0,0,0,0] [4] [] t1466 = true := by
  decide +kernel
def t270 : CertTree := (.branch false t1466 [(0,t1467),(2,t1468),(4,t1469),(6,t1470),(7,t1471),(8,t1472),(9,t1473)])
theorem t270_ok : checkTreeNode 11 72 4 [0,2,0,1,0,3,0,0,0,0] [] [] t270 = true := by
  dsimp only [t270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1466_ok,t1467_ok,t1468_ok,t1469_ok,t1470_ok,t1471_ok,t1472_ok,t1473_ok]
  decide +kernel
end Pure11L72
