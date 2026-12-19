import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159950 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t159950_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,11,12,3,6,4] [] [] t159950 = true := by
  decide +kernel
def t159949 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t159949_ok : checkTreeNode 12 85 13 [1,7,0,2,12,5,11,0,3,6,4] [] [] t159949 = true := by
  decide +kernel
def t159948 : CertTree := (.dual 10002 [(1429,p 0x2e420e21061e3148),(714,p 0x25081a3148)] [])
theorem t159948_ok : checkTreeNode 12 85 13 [1,7,12,2,0,5,11,0,3,6,4] [] [] t159948 = true := by
  decide +kernel
def t159947 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159947_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,11,0,3,6,4] [12] [] t159947 = true := by
  decide +kernel
def t159946 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t159946_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,8,12,3,7,4] [] [] t159946 = true := by
  decide +kernel
def t159945 : CertTree := (.conflictDup 3 5 8 11)
theorem t159945_ok : checkTreeNode 12 85 13 [1,5,0,2,12,9,8,0,3,7,4] [] [] t159945 = true := by
  decide +kernel
def t159944 : CertTree := (.conflictDup 2 4 8 11)
theorem t159944_ok : checkTreeNode 12 85 13 [1,5,12,2,0,9,8,0,3,7,4] [] [] t159944 = true := by
  decide +kernel
def t159943 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159943_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,8,0,3,7,4] [12] [] t159943 = true := by
  decide +kernel
def t159942 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t159942_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,12,3,7,4] [] [] t159942 = true := by
  decide +kernel
def t159941 : CertTree := (.conflictDup 3 5 8 11)
theorem t159941_ok : checkTreeNode 12 85 13 [1,5,0,2,12,8,9,0,3,7,4] [] [] t159941 = true := by
  decide +kernel
def t159940 : CertTree := (.conflictDup 2 4 8 11)
theorem t159940_ok : checkTreeNode 12 85 13 [1,5,12,2,0,8,9,0,3,7,4] [] [] t159940 = true := by
  decide +kernel
def t159939 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159939_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,0,3,7,4] [12] [] t159939 = true := by
  decide +kernel
def t121285 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t121285_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,0,11,3,6,4] [] [] t121285 = true := by
  decide +kernel
def t121284 : CertTree := (.branch false t159947 [(2,t159948),(4,t159949),(7,t159950)])
theorem t121284_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,11,0,3,6,4] [] [] t121284 = true := by
  dsimp only [t121284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159947_ok,t159948_ok,t159949_ok,t159950_ok]
  decide +kernel
def t121283 : CertTree := (.conflictDup 3 5 8 11)
theorem t121283_ok : checkTreeNode 12 85 12 [1,7,0,2,11,5,0,0,3,6,4] [] [] t121283 = true := by
  decide +kernel
def t121282 : CertTree := (.conflictDup 2 4 8 11)
theorem t121282_ok : checkTreeNode 12 85 12 [1,7,11,2,0,5,0,0,3,6,4] [] [] t121282 = true := by
  decide +kernel
def t121281 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t121281_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,0,0,3,6,4] [11] [] t121281 = true := by
  decide +kernel
def t121280 : CertTree := (.branch false t159943 [(2,t159944),(4,t159945),(7,t159946)])
theorem t121280_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,0,3,7,4] [] [] t121280 = true := by
  dsimp only [t121280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159943_ok,t159944_ok,t159945_ok,t159946_ok]
  decide +kernel
def t121279 : CertTree := (.branch false t159939 [(2,t159940),(4,t159941),(7,t159942)])
theorem t121279_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,0,3,7,4] [] [] t121279 = true := by
  dsimp only [t121279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159939_ok,t159940_ok,t159941_ok,t159942_ok]
  decide +kernel
def t84321 : CertTree := (.conflictDup 6 8 8 11)
theorem t84321_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,5,10,3,8,4] [] [] t84321 = true := by
  decide +kernel
def t84320 : CertTree := (.conflictDup 3 5 9 11)
theorem t84320_ok : checkTreeNode 12 85 11 [1,6,0,2,10,9,5,0,3,8,4] [] [] t84320 = true := by
  decide +kernel
def t84319 : CertTree := (.conflictDup 2 4 9 11)
theorem t84319_ok : checkTreeNode 12 85 11 [1,6,10,2,0,9,5,0,3,8,4] [] [] t84319 = true := by
  decide +kernel
def t84318 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84318_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,5,0,3,8,4] [10] [] t84318 = true := by
  decide +kernel
def t84317 : CertTree := (.branch false t121281 [(2,t121282),(4,t121283),(6,t121284),(7,t121285)])
theorem t84317_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,0,0,3,6,4] [] [] t84317 = true := by
  dsimp only [t84317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121281_ok,t121282_ok,t121283_ok,t121284_ok,t121285_ok]
  decide +kernel
def t84316 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t84316_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,10,3,8,4] [] [] t84316 = true := by
  decide +kernel
def t84315 : CertTree := (.conflictDup 3 5 9 11)
theorem t84315_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,9,0,3,8,4] [] [] t84315 = true := by
  decide +kernel
def t84314 : CertTree := (.conflictDup 2 4 9 11)
theorem t84314_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,9,0,3,8,4] [] [] t84314 = true := by
  decide +kernel
def t84313 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84313_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,0,3,8,4] [10] [] t84313 = true := by
  decide +kernel
def t84312 : CertTree := (.advance 9 11 t121280)
theorem t84312_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,3,7,4] [] [] t84312 = true := by
  dsimp only [t84312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121280_ok]
  decide +kernel
def t84311 : CertTree := (.advance 9 11 t121279)
theorem t84311_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,3,7,4] [] [] t84311 = true := by
  dsimp only [t84311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121279_ok]
  decide +kernel
def t84310 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t84310_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,7,10,3,8,4] [] [] t84310 = true := by
  decide +kernel
def t84309 : CertTree := (.conflictDup 3 5 9 11)
theorem t84309_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,7,0,3,8,4] [] [] t84309 = true := by
  decide +kernel
def t84308 : CertTree := (.conflictDup 2 4 9 11)
theorem t84308_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,7,0,3,8,4] [] [] t84308 = true := by
  decide +kernel
def t84307 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84307_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,7,0,3,8,4] [10] [] t84307 = true := by
  decide +kernel
def t84306 : CertTree := (.conflictDup 7 9 9 11)
theorem t84306_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,7,10,3,9,4] [] [] t84306 = true := by
  decide +kernel
def t84305 : CertTree := (.conflictDup 3 5 8 10)
theorem t84305_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,7,0,3,9,4] [] [] t84305 = true := by
  decide +kernel
def t84304 : CertTree := (.conflictDup 0 3 8 11)
theorem t84304_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,7,0,3,9,4] [] [] t84304 = true := by
  decide +kernel
def t84303 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84303_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,7,0,3,9,4] [10] [] t84303 = true := by
  decide +kernel
def t84302 : CertTree := (.dual 10002 [(417,p 0x22414834618830c2),(416,p 0x1e394824418820c2),(417,p 0x1a314824418820c2)] [])
theorem t84302_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,10,3,8,4] [] [] t84302 = true := by
  decide +kernel
def t84301 : CertTree := (.conflictDup 3 5 9 11)
theorem t84301_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,9,0,3,8,4] [] [] t84301 = true := by
  decide +kernel
def t84300 : CertTree := (.conflictDup 2 4 9 11)
theorem t84300_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,9,0,3,8,4] [] [] t84300 = true := by
  decide +kernel
def t84299 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84299_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,9,0,3,8,4] [10] [] t84299 = true := by
  decide +kernel
def t84298 : CertTree := (.conflictDup 7 9 9 11)
theorem t84298_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,8,10,3,9,4] [] [] t84298 = true := by
  decide +kernel
def t84297 : CertTree := (.conflictDup 3 5 8 10)
theorem t84297_ok : checkTreeNode 12 85 11 [1,5,0,2,10,7,8,0,3,9,4] [] [] t84297 = true := by
  decide +kernel
def t84296 : CertTree := (.conflictDup 0 3 8 11)
theorem t84296_ok : checkTreeNode 12 85 11 [1,5,10,2,0,7,8,0,3,9,4] [] [] t84296 = true := by
  decide +kernel
def t84295 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84295_ok : checkTreeNode 12 85 11 [1,5,0,2,0,7,8,0,3,9,4] [10] [] t84295 = true := by
  decide +kernel
def t48405 : CertTree := (.conflictDup 7 9 9 11)
theorem t48405_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,5,9,3,8,4] [] [] t48405 = true := by
  decide +kernel
def t48404 : CertTree := (.branch false t84318 [(2,t84319),(4,t84320),(7,t84321)])
theorem t48404_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,5,0,3,8,4] [] [] t48404 = true := by
  dsimp only [t48404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84318_ok,t84319_ok,t84320_ok,t84321_ok]
  decide +kernel
def t48403 : CertTree := (.conflictDup 3 5 8 10)
theorem t48403_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,5,0,3,8,4] [] [] t48403 = true := by
  decide +kernel
def t48402 : CertTree := (.conflictDup 1 3 8 11)
theorem t48402_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,5,0,3,8,4] [] [] t48402 = true := by
  decide +kernel
def t48401 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48401_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,5,0,3,8,4] [9] [] t48401 = true := by
  decide +kernel
def t48400 : CertTree := (.advance 9 11 t84317)
theorem t48400_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,0,0,3,6,4] [] [] t48400 = true := by
  dsimp only [t48400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84317_ok]
  decide +kernel
def t48399 : CertTree := (.conflictDup 7 9 9 11)
theorem t48399_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,9,3,8,4] [] [] t48399 = true := by
  decide +kernel
def t48398 : CertTree := (.branch false t84313 [(2,t84314),(4,t84315),(7,t84316)])
theorem t48398_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,9,0,3,8,4] [] [] t48398 = true := by
  dsimp only [t48398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84313_ok,t84314_ok,t84315_ok,t84316_ok]
  decide +kernel
def t48397 : CertTree := (.conflictDup 3 5 8 10)
theorem t48397_ok : checkTreeNode 12 85 10 [1,6,0,2,9,5,0,0,3,8,4] [] [] t48397 = true := by
  decide +kernel
def t48396 : CertTree := (.conflictDup 1 3 8 11)
theorem t48396_ok : checkTreeNode 12 85 10 [1,6,9,2,0,5,0,0,3,8,4] [] [] t48396 = true := by
  decide +kernel
def t48395 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48395_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,0,3,8,4] [9] [] t48395 = true := by
  decide +kernel
def t48394 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48394_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,9,3,7,4] [] [] t48394 = true := by
  decide +kernel
def t48393 : CertTree := (.advance 8 10 t84312)
theorem t48393_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,8,0,3,7,4] [] [] t48393 = true := by
  dsimp only [t48393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84312_ok]
  decide +kernel
def t48392 : CertTree := (.conflictDup 3 5 9 11)
theorem t48392_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,8,0,3,7,4] [] [] t48392 = true := by
  decide +kernel
def t48391 : CertTree := (.conflictDup 2 4 9 11)
theorem t48391_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,8,0,3,7,4] [] [] t48391 = true := by
  decide +kernel
def t48390 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48390_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,3,7,4] [9] [] t48390 = true := by
  decide +kernel
def t48389 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t48389_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,9,3,7,4] [] [] t48389 = true := by
  decide +kernel
def t48388 : CertTree := (.advance 8 10 t84311)
theorem t48388_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,0,3,7,4] [] [] t48388 = true := by
  dsimp only [t48388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84311_ok]
  decide +kernel
def t48387 : CertTree := (.conflictDup 3 5 9 11)
theorem t48387_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,0,3,7,4] [] [] t48387 = true := by
  decide +kernel
def t48386 : CertTree := (.conflictDup 2 4 9 11)
theorem t48386_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,0,3,7,4] [] [] t48386 = true := by
  decide +kernel
def t48385 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48385_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,3,7,4] [9] [] t48385 = true := by
  decide +kernel
def t48384 : CertTree := (.conflictDup 7 9 9 11)
theorem t48384_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,7,9,3,8,4] [] [] t48384 = true := by
  decide +kernel
def t48383 : CertTree := (.branch false t84307 [(2,t84308),(4,t84309),(7,t84310)])
theorem t48383_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,7,0,3,8,4] [] [] t48383 = true := by
  dsimp only [t48383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84307_ok,t84308_ok,t84309_ok,t84310_ok]
  decide +kernel
def t48382 : CertTree := (.conflictDup 3 5 8 10)
theorem t48382_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,7,0,3,8,4] [] [] t48382 = true := by
  decide +kernel
def t48381 : CertTree := (.conflictDup 0 3 8 11)
theorem t48381_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,7,0,3,8,4] [] [] t48381 = true := by
  decide +kernel
def t48380 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t48380_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,7,0,3,8,4] [9] [] t48380 = true := by
  decide +kernel
def t48379 : CertTree := (.branch false t84303 [(2,t84304),(4,t84305),(7,t84306)])
theorem t48379_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,0,3,9,4] [] [] t48379 = true := by
  dsimp only [t48379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84303_ok,t84304_ok,t84305_ok,t84306_ok]
  decide +kernel
def t48378 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t48378_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,9,3,0,4] [] [] t48378 = true := by
  decide +kernel
def t48377 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t48377_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,7,0,3,0,4] [] [] t48377 = true := by
  decide +kernel
def t48376 : CertTree := (.conflictDup 0 3 5 7)
theorem t48376_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,7,0,3,0,4] [] [] t48376 = true := by
  decide +kernel
def t48375 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48375_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,7,0,3,0,4] [9] [] t48375 = true := by
  decide +kernel
def t48374 : CertTree := (.conflictDup 7 9 9 11)
theorem t48374_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,9,3,8,4] [] [] t48374 = true := by
  decide +kernel
def t48373 : CertTree := (.branch false t84299 [(2,t84300),(4,t84301),(7,t84302)])
theorem t48373_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,9,0,3,8,4] [] [] t48373 = true := by
  dsimp only [t48373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84299_ok,t84300_ok,t84301_ok,t84302_ok]
  decide +kernel
def t48372 : CertTree := (.conflictDup 3 5 8 10)
theorem t48372_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,0,0,3,8,4] [] [] t48372 = true := by
  decide +kernel
def t48371 : CertTree := (.conflictDup 0 3 8 11)
theorem t48371_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,0,0,3,8,4] [] [] t48371 = true := by
  decide +kernel
def t48370 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48370_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,0,0,3,8,4] [9] [] t48370 = true := by
  decide +kernel
def t48369 : CertTree := (.branch false t84295 [(2,t84296),(4,t84297),(7,t84298)])
theorem t48369_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,0,3,9,4] [] [] t48369 = true := by
  dsimp only [t48369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84295_ok,t84296_ok,t84297_ok,t84298_ok]
  decide +kernel
def t48368 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t48368_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,9,3,0,4] [] [] t48368 = true := by
  decide +kernel
def t48367 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t48367_ok : checkTreeNode 12 85 10 [1,5,0,2,9,7,8,0,3,0,4] [] [] t48367 = true := by
  decide +kernel
def t48366 : CertTree := (.conflictDup 0 3 5 7)
theorem t48366_ok : checkTreeNode 12 85 10 [1,5,9,2,0,7,8,0,3,0,4] [] [] t48366 = true := by
  decide +kernel
def t48365 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48365_ok : checkTreeNode 12 85 10 [1,5,0,2,0,7,8,0,3,0,4] [9] [] t48365 = true := by
  decide +kernel
def t24835 : CertTree := (.branch false t48401 [(2,t48402),(4,t48403),(5,t48404),(7,t48405)])
theorem t24835_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,0,3,8,4] [] [] t24835 = true := by
  dsimp only [t24835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48401_ok,t48402_ok,t48403_ok,t48404_ok,t48405_ok]
  decide +kernel
def t24834 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24834_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,8,3,0,4] [] [] t24834 = true := by
  decide +kernel
def t24833 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t24833_ok : checkTreeNode 12 85 9 [1,6,0,2,0,8,5,0,3,0,4] [] [] t24833 = true := by
  decide +kernel
def t24832 : CertTree := (.dual 8 [(1,p 0x172d492e520e44731439882c518820c2),(1,p 0xa528318c)] [])
theorem t24832_ok : checkTreeNode 12 85 9 [1,6,0,2,8,0,5,0,3,0,4] [] [] t24832 = true := by
  decide +kernel
def t24831 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t24831_ok : checkTreeNode 12 85 9 [1,6,8,2,0,0,5,0,3,0,4] [] [] t24831 = true := by
  decide +kernel
def t24830 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t24830_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,0,3,0,4] [8] [] t24830 = true := by
  decide +kernel
def t24829 : CertTree := (.advance 8 10 t48400)
theorem t24829_ok : checkTreeNode 12 85 9 [1,7,0,2,0,5,0,0,3,6,4] [] [] t24829 = true := by
  dsimp only [t24829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48400_ok]
  decide +kernel
def t24828 : CertTree := (.branch false t48395 [(2,t48396),(4,t48397),(6,t48398),(7,t48399)])
theorem t24828_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,0,3,8,4] [] [] t24828 = true := by
  dsimp only [t24828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48395_ok,t48396_ok,t48397_ok,t48398_ok,t48399_ok]
  decide +kernel
def t24827 : CertTree := (.dual 10004 [(213,p 0x172d4916a41524e622414834618830c2),(638,p 0x172d4916a41324e61e39482c418820c2),(426,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t24827_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,8,3,0,4] [] [] t24827 = true := by
  decide +kernel
def t24826 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t24826_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,8,0,3,0,4] [] [] t24826 = true := by
  decide +kernel
def t24825 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t24825_ok : checkTreeNode 12 85 9 [1,6,0,2,8,5,0,0,3,0,4] [] [] t24825 = true := by
  decide +kernel
def t24824 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t24824_ok : checkTreeNode 12 85 9 [1,6,8,2,0,5,0,0,3,0,4] [] [] t24824 = true := by
  decide +kernel
def t24823 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24823_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,0,3,0,4] [8] [] t24823 = true := by
  decide +kernel
def t24822 : CertTree := (.conflictDup 7 9 9 11)
theorem t24822_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,8,3,7,4] [] [] t24822 = true := by
  decide +kernel
def t24821 : CertTree := (.branch false t48390 [(2,t48391),(4,t48392),(5,t48393),(7,t48394)])
theorem t24821_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,0,3,7,4] [] [] t24821 = true := by
  dsimp only [t24821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48390_ok,t48391_ok,t48392_ok,t48393_ok,t48394_ok]
  decide +kernel
def t24820 : CertTree := (.branch false t48385 [(2,t48386),(4,t48387),(6,t48388),(7,t48389)])
theorem t24820_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,0,3,7,4] [] [] t24820 = true := by
  dsimp only [t24820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48385_ok,t48386_ok,t48387_ok,t48388_ok,t48389_ok]
  decide +kernel
def t24819 : CertTree := (.conflictDup 3 5 8 10)
theorem t24819_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,0,0,3,7,4] [] [] t24819 = true := by
  decide +kernel
def t24818 : CertTree := (.conflictDup 0 3 8 11)
theorem t24818_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,0,0,3,7,4] [] [] t24818 = true := by
  decide +kernel
def t24817 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24817_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,3,7,4] [8] [] t24817 = true := by
  decide +kernel
def t24816 : CertTree := (.branch false t48380 [(2,t48381),(4,t48382),(5,t48383),(7,t48384)])
theorem t24816_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,0,3,8,4] [] [] t24816 = true := by
  dsimp only [t24816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48380_ok,t48381_ok,t48382_ok,t48383_ok,t48384_ok]
  decide +kernel
def t24815 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24815_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,8,3,0,4] [] [] t24815 = true := by
  decide +kernel
def t24814 : CertTree := (.branch false t48375 [(2,t48376),(4,t48377),(7,t48378),(9,t48379)])
theorem t24814_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,7,0,3,0,4] [] [] t24814 = true := by
  dsimp only [t24814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48375_ok,t48376_ok,t48377_ok,t48378_ok,t48379_ok]
  decide +kernel
def t24813 : CertTree := (.dual 8 [(1,p 0x172d492e520e44731439882c518820c2),(1,p 0xa528318c)] [])
theorem t24813_ok : checkTreeNode 12 85 9 [1,5,0,2,8,0,7,0,3,0,4] [] [] t24813 = true := by
  decide +kernel
def t24812 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t24812_ok : checkTreeNode 12 85 9 [1,5,8,2,0,0,7,0,3,0,4] [] [] t24812 = true := by
  decide +kernel
def t24811 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t24811_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,7,0,3,0,4] [8] [] t24811 = true := by
  decide +kernel
def t24810 : CertTree := (.branch false t48370 [(2,t48371),(4,t48372),(6,t48373),(7,t48374)])
theorem t24810_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,0,3,8,4] [] [] t24810 = true := by
  dsimp only [t24810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48370_ok,t48371_ok,t48372_ok,t48373_ok,t48374_ok]
  decide +kernel
def t24809 : CertTree := (.dual 10002 [(286,p 0x172d4916a41728e626414834618830c2),(95,p 0x172d4916a41524e61e39482c418820c2),(762,p 0x172d4916a41320e61e31482c418820c2),(95,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t24809_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,8,3,0,4] [] [] t24809 = true := by
  decide +kernel
def t24808 : CertTree := (.branch false t48365 [(2,t48366),(4,t48367),(7,t48368),(9,t48369)])
theorem t24808_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,8,0,3,0,4] [] [] t24808 = true := by
  dsimp only [t24808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48365_ok,t48366_ok,t48367_ok,t48368_ok,t48369_ok]
  decide +kernel
def t24807 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t24807_ok : checkTreeNode 12 85 9 [1,5,0,2,8,7,0,0,3,0,4] [] [] t24807 = true := by
  decide +kernel
def t24806 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24806_ok : checkTreeNode 12 85 9 [1,5,8,2,0,7,0,0,3,0,4] [] [] t24806 = true := by
  decide +kernel
def t24805 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24805_ok : checkTreeNode 12 85 9 [1,5,0,2,0,7,0,0,3,0,4] [8] [] t24805 = true := by
  decide +kernel
def t12095 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12095_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,7,3,5,4] [] [] t12095 = true := by
  decide +kernel
def t12094 : CertTree := (.dual 20 [(2,p 0x5cb41c4a0c3c72905922082),(3,p 0x2c529048a1082),(1,p 0xa1082)] [])
theorem t12094_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,7,0,3,5,4] [] [] t12094 = true := by
  decide +kernel
def t12093 : CertTree := (.conflictDup 3 5 9 11)
theorem t12093_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,0,0,3,5,4] [] [] t12093 = true := by
  decide +kernel
def t12092 : CertTree := (.conflictDup 2 4 9 11)
theorem t12092_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,0,0,3,5,4] [] [] t12092 = true := by
  decide +kernel
def t12091 : CertTree := (.conflictDup 0 2 8 10)
theorem t12091_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,0,0,3,5,4] [] [] t12091 = true := by
  decide +kernel
def t12090 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12090_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,0,3,5,4] [7] [] t12090 = true := by
  decide +kernel
def t12089 : CertTree := (.branch false t24830 [(2,t24831),(4,t24832),(5,t24833),(7,t24834),(9,t24835)])
theorem t12089_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,5,0,3,0,4] [] [] t12089 = true := by
  dsimp only [t12089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24830_ok,t24831_ok,t24832_ok,t24833_ok,t24834_ok,t24835_ok]
  decide +kernel
def t12088 : CertTree := (.conflictDup 7 9 9 11)
theorem t12088_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,7,3,6,4] [] [] t12088 = true := by
  decide +kernel
def t12087 : CertTree := (.dual 20 [(2,p 0x5cb41c4a0c3c72905922082),(3,p 0x2c529048a1082),(1,p 0xa1082)] [])
theorem t12087_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,7,0,3,6,4] [] [] t12087 = true := by
  decide +kernel
def t12086 : CertTree := (.conflictDup 3 5 8 10)
theorem t12086_ok : checkTreeNode 12 85 8 [1,0,0,2,7,5,0,0,3,6,4] [] [] t12086 = true := by
  decide +kernel
def t12085 : CertTree := (.conflictDup 2 4 8 10)
theorem t12085_ok : checkTreeNode 12 85 8 [1,0,7,2,0,5,0,0,3,6,4] [] [] t12085 = true := by
  decide +kernel
def t12084 : CertTree := (.advance 0 2 t24829)
theorem t12084_ok : checkTreeNode 12 85 8 [1,7,0,2,0,5,0,0,3,6,4] [] [] t12084 = true := by
  dsimp only [t12084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24829_ok]
  decide +kernel
def t12083 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12083_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,0,3,6,4] [7] [] t12083 = true := by
  decide +kernel
def t12082 : CertTree := (.branch false t24823 [(2,t24824),(4,t24825),(6,t24826),(7,t24827),(9,t24828)])
theorem t12082_ok : checkTreeNode 12 85 8 [1,6,0,2,0,5,0,0,3,0,4] [] [] t12082 = true := by
  dsimp only [t12082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24823_ok,t24824_ok,t24825_ok,t24826_ok,t24827_ok,t24828_ok]
  decide +kernel
def t12081 : CertTree := (.branch false t24817 [(2,t24818),(4,t24819),(5,t24820),(6,t24821),(7,t24822)])
theorem t12081_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,0,3,7,4] [] [] t12081 = true := by
  dsimp only [t12081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24817_ok,t24818_ok,t24819_ok,t24820_ok,t24821_ok,t24822_ok]
  decide +kernel
def t12080 : CertTree := (.dual 10000 [(333,p 0x2e5a922d482e9a239482c518828c2),(334,p 0x2e5a922d482a99e39482c518828c2),(666,p 0x2e5a922d482689a314824418820c2),(1000,p 0x294a1a294a)] [])
theorem t12080_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,7,3,0,4] [] [] t12080 = true := by
  decide +kernel
def t12079 : CertTree := (.branch false t24811 [(2,t24812),(4,t24813),(5,t24814),(7,t24815),(9,t24816)])
theorem t12079_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,7,0,3,0,4] [] [] t12079 = true := by
  dsimp only [t12079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24811_ok,t24812_ok,t24813_ok,t24814_ok,t24815_ok,t24816_ok]
  decide +kernel
def t12078 : CertTree := (.branch false t24805 [(2,t24806),(4,t24807),(6,t24808),(7,t24809),(9,t24810)])
theorem t12078_ok : checkTreeNode 12 85 8 [1,5,0,2,0,7,0,0,3,0,4] [] [] t12078 = true := by
  dsimp only [t12078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24805_ok,t24806_ok,t24807_ok,t24808_ok,t24809_ok,t24810_ok]
  decide +kernel
def t12077 : CertTree := (.dual 10003 [(128,p 0x2e5a925d74c8314398834518828c2),(641,p 0x2e5a925d54c7314398834518828c2),(257,p 0x2e5a925d544731439882c518828c2),(384,p 0x172d492679a318a),(385,p 0x1729491e318c)] [])
theorem t12077_ok : checkTreeNode 12 85 8 [1,5,0,2,7,0,0,0,3,0,4] [] [] t12077 = true := by
  decide +kernel
def t12076 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t12076_ok : checkTreeNode 12 85 8 [1,5,7,2,0,0,0,0,3,0,4] [] [] t12076 = true := by
  decide +kernel
def t12075 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t12075_ok : checkTreeNode 12 85 8 [1,5,0,2,0,0,0,0,3,0,4] [7] [] t12075 = true := by
  decide +kernel
def t5049 : CertTree := (.conflictDup 7 9 9 11)
theorem t5049_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,6,3,5,4] [] [] t5049 = true := by
  decide +kernel
def t5048 : CertTree := (.dual 9999 [(323,p 0xb9683933c72905922082),(967,p 0xb94838f3c72905922082),(484,p 0xf2c529048a1082),(645,p 0x18c60a1082)] [])
theorem t5048_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,0,3,5,4] [] [] t5048 = true := by
  decide +kernel
def t5047 : CertTree := (.branch false t12090 [(1,t12091),(2,t12092),(4,t12093),(6,t12094),(7,t12095)])
theorem t5047_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,0,3,5,4] [] [] t5047 = true := by
  dsimp only [t5047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12090_ok,t12091_ok,t12092_ok,t12093_ok,t12094_ok,t12095_ok]
  decide +kernel
def t5046 : CertTree := (.conflictDup 3 5 8 10)
theorem t5046_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,0,3,5,4] [] [] t5046 = true := by
  decide +kernel
def t5045 : CertTree := (.conflictDup 2 4 8 10)
theorem t5045_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,0,3,5,4] [] [] t5045 = true := by
  decide +kernel
def t5044 : CertTree := (.dual 10002 [(1667,p 0xaa679a314824418820c2),(1666,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t5044_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,0,3,5,4] [] [] t5044 = true := by
  decide +kernel
def t5043 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t5043_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,0,3,5,4] [6] [] t5043 = true := by
  decide +kernel
def t5042 : CertTree := (.dual 9999 [(323,p 0xb9683933c72905922082),(967,p 0xb94838f3c72905922082),(484,p 0xf2c529048a1082),(645,p 0x18c60a1082)] [])
theorem t5042_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,3,6,4] [] [] t5042 = true := by
  decide +kernel
def t5041 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t5041_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,6,3,0,4] [] [] t5041 = true := by
  decide +kernel
def t5040 : CertTree := (.dual 10003 [(714,p 0x2e5a925c941c4a0c3c72905922082),(715,p 0x2e5a9254941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t5040_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,5,0,3,0,4] [] [] t5040 = true := by
  decide +kernel
def t5039 : CertTree := (.dual 10003 [(29,p 0x2e5a925cb41cb96628b31079e3882),(683,p 0x2e5a925cb41c99062873106962882),(269,p 0x2e5a9254941c89062873106962882),(9,p 0x2e5a924c841c78e628731058e1882),(1000,p 0x2d4a0a1082)] [])
theorem t5039_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,5,0,3,0,4] [] [] t5039 = true := by
  decide +kernel
def t5038 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t5038_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,5,0,3,0,4] [] [] t5038 = true := by
  decide +kernel
def t5037 : CertTree := (.advance 0 2 t12089)
theorem t5037_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,5,0,3,0,4] [] [] t5037 = true := by
  dsimp only [t5037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12089_ok]
  decide +kernel
def t5036 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t5036_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,3,0,4] [6] [] t5036 = true := by
  decide +kernel
def t5035 : CertTree := (.branch false t12083 [(1,t12084),(2,t12085),(4,t12086),(6,t12087),(7,t12088)])
theorem t5035_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,3,6,4] [] [] t5035 = true := by
  dsimp only [t5035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12083_ok,t12084_ok,t12085_ok,t12086_ok,t12087_ok,t12088_ok]
  decide +kernel
def t5034 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc3c72906922082),(2,p 0xa5281084)] [])
theorem t5034_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,6,3,0,4] [] [] t5034 = true := by
  decide +kernel
def t5033 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c3c72906922082),(2,p 0xa5281084)] [])
theorem t5033_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,6,0,3,0,4] [] [] t5033 = true := by
  decide +kernel
def t5032 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e60e72873906922082),(2,p 0xa5281084)] [])
theorem t5032_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,0,0,3,0,4] [] [] t5032 = true := by
  decide +kernel
def t5031 : CertTree := (.dual 8 [(1,p 0x2e5a925d324e61e394818a3122082),(2,p 0xa5281084)] [])
theorem t5031_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,0,0,3,0,4] [] [] t5031 = true := by
  decide +kernel
def t5030 : CertTree := (.advance 0 2 t12082)
theorem t5030_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,0,0,3,0,4] [] [] t5030 = true := by
  dsimp only [t5030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12082_ok]
  decide +kernel
def t5029 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5029_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,3,0,4] [6] [] t5029 = true := by
  decide +kernel
def t5028 : CertTree := (.branch false t12075 [(2,t12076),(4,t12077),(5,t12078),(6,t12079),(7,t12080),(9,t12081)])
theorem t5028_ok : checkTreeNode 12 85 7 [1,5,0,2,0,0,0,0,3,0,4] [] [] t5028 = true := by
  dsimp only [t5028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12075_ok,t12076_ok,t12077_ok,t12078_ok,t12079_ok,t12080_ok,t12081_ok]
  decide +kernel
def t1782 : CertTree := (.branch false t5043 [(1,t5044),(2,t5045),(4,t5046),(5,t5047),(6,t5048),(7,t5049)])
theorem t1782_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,3,5,4] [] [] t1782 = true := by
  dsimp only [t1782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5043_ok,t5044_ok,t5045_ok,t5046_ok,t5047_ok,t5048_ok,t5049_ok]
  decide +kernel
def t1781 : CertTree := (.dual 9998 [(31,p 0x5cb5245a905d75c829069a3082),(32,p 0x5cb5245a905d34c72906962882),(126,p 0x5cb5245a905d34c62905922082),(31,p 0x5cb5245a905d34462905922082),(1069,p 0x5cb5245a904d13c62905922082),(63,p 0x5cb5245a904d134629038e1882),(157,p 0x5cb5245a904cd34529038e1882),(63,p 0x5cb5245a904cd34529038a1082),(535,p 0xd14a50a1082)] [])
theorem t1781_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,5,3,0,4] [] [] t1781 = true := by
  decide +kernel
def t1780 : CertTree := (.branch false t5036 [(1,t5037),(2,t5038),(4,t5039),(5,t5040),(7,t5041),(9,t5042)])
theorem t1780_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,0,3,0,4] [] [] t1780 = true := by
  dsimp only [t1780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5036_ok,t5037_ok,t5038_ok,t5039_ok,t5040_ok,t5041_ok,t5042_ok]
  decide +kernel
def t1779 : CertTree := (.branch false t5029 [(1,t5030),(2,t5031),(4,t5032),(6,t5033),(7,t5034),(9,t5035)])
theorem t1779_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,0,3,0,4] [] [] t1779 = true := by
  dsimp only [t1779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5029_ok,t5030_ok,t5031_ok,t5032_ok,t5033_ok,t5034_ok,t5035_ok]
  decide +kernel
def t1778 : CertTree := (.dual 400 [(22,p 0x5cb524bae89062883106962882),(2,p 0x5cb524bae88e62873105962882),(18,p 0x5cb524ba678e62873105962882),(13,p 0x172d492279a318a18c40a1082),(19,p 0x5a9444f18c60a1082)] [])
theorem t1778_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,0,3,0,4] [] [] t1778 = true := by
  decide +kernel
def t1777 : CertTree := (.dual 10003 [(714,p 0x5cb524ba689e394814a3122082),(715,p 0x5cb524ba689e314814a3122082),(357,p 0xb96a48f3cb14a40a1082),(714,p 0x1084)] [])
theorem t1777_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,0,3,0,4] [] [] t1777 = true := by
  decide +kernel
def t1776 : CertTree := (.advance 0 2 t5028)
theorem t1776_ok : checkTreeNode 12 85 6 [1,5,0,2,0,0,0,0,3,0,4] [] [] t1776 = true := by
  dsimp only [t1776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5028_ok]
  decide +kernel
def t1775 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t1775_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,3,0,4] [5] [] t1775 = true := by
  decide +kernel
def t480 : CertTree := (.branch false t1775 [(1,t1776),(2,t1777),(4,t1778),(5,t1779),(6,t1780),(7,t1781),(9,t1782)])
theorem t480_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,3,0,4] [] [] t480 = true := by
  dsimp only [t480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1775_ok,t1776_ok,t1777_ok,t1778_ok,t1779_ok,t1780_ok,t1781_ok,t1782_ok]
  decide +kernel
def t479 : CertTree := (.dual 10000 [(526,p 0x172d6a16b4975533c72905922082),(790,p 0x172d6a16b4974cf3c72905922082),(131,p 0x172d6a16b49544f3462904922082),(132,p 0x172d6a16b48f34b14a40a1082),(395,p 0x5ad618c60a1082)] [])
theorem t479_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,3,4,0] [] [] t479 = true := by
  decide +kernel
def t478 : CertTree := (.dual 10000 [(526,p 0x175cb5245a905533c72905922082),(790,p 0x175cb5245a904cf3c72905922082),(131,p 0x175cb524529044f3462904922082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t478_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,4,3,0,0] [] [] t478 = true := by
  decide +kernel
def t477 : CertTree := (.dual 10000 [(526,p 0x175cb524b9483933c72905922082),(790,p 0x175cb524b92838f3c72905922082),(131,p 0x175cb524a90838f3462904922082),(132,p 0xbae5a9234b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t477_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,4,0,3,0,0] [] [] t477 = true := by
  decide +kernel
def t476 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba641cc3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t476_ok : checkTreeNode 12 85 5 [1,0,0,2,0,4,0,0,3,0,0] [] [] t476 = true := by
  decide +kernel
def t475 : CertTree := (.dual 10000 [(526,p 0x175cb524baa98e62873105922082),(790,p 0x175cb524ba678e62873105922082),(131,p 0x175cb524aa278c62863104922082),(132,p 0x2eb96a48f18c60a1082),(395,p 0x2e529418c60a1082)] [])
theorem t475_ok : checkTreeNode 12 85 5 [1,0,0,2,4,0,0,0,3,0,0] [] [] t475 = true := by
  decide +kernel
def t474 : CertTree := (.dual 10000 [(526,p 0x175cb524baa99e394814a3122082),(790,p 0x175cb524ba679e394814a3122082),(131,p 0xbae5a925513cd18a4122082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t474_ok : checkTreeNode 12 85 5 [1,0,4,2,0,0,0,0,3,0,0] [] [] t474 = true := by
  decide +kernel
def t473 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t473_ok : checkTreeNode 12 85 5 [1,4,0,2,0,0,0,0,3,0,0] [] [] t473 = true := by
  decide +kernel
def t472 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d34472906962882),(1,p 0x2eb96a4974d13c62905922082),(2,p 0x2eb96a4974513c62904922082),(3,p 0x2eb96a49144f34529038e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t472_ok : checkTreeNode 12 85 5 [1,0,0,2,0,0,0,0,3,0,0] [4] [] t472 = true := by
  decide +kernel
def t90 : CertTree := (.dual 48 [(2,p 0x5d75d75d320c51e6962882),(1,p 0x5d75d74d11cc51a5922082),(2,p 0x5d75d74511cc51a4922082),(3,p 0x5d75d144f18c51638e1882),(1,p 0x5cb52889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t90_ok : checkTreeNode 12 85 4 [1,0,0,0,2,0,0,0,0,0,0] [3] [] t90 = true := by
  decide +kernel
def t87 : CertTree := (.branch false t472 [(1,t473),(2,t474),(4,t475),(5,t476),(6,t477),(7,t478),(9,t479),(10,t480)])
theorem t87_ok : checkTreeNode 12 85 4 [1,0,0,2,0,0,0,0,3,0,0] [] [] t87 = true := by
  dsimp only [t87, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t472_ok,t473_ok,t474_ok,t475_ok,t476_ok,t477_ok,t478_ok,t479_ok,t480_ok]
  decide +kernel
end Pure12L85
