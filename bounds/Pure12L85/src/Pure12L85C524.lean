import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189963 : CertTree := (.conflictDup 4 7 7 11)
theorem t189963_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,10,13,2,7,5] [] [] t189963 = true := by
  decide +kernel
def t189962 : CertTree := (.conflictDup 1 3 5 7)
theorem t189962_ok : checkTreeNode 12 85 14 [1,3,13,8,11,6,10,0,2,7,5] [] [] t189962 = true := by
  decide +kernel
def t189961 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189961_ok : checkTreeNode 12 85 14 [1,3,0,8,11,6,10,0,2,7,5] [13] [] t189961 = true := by
  decide +kernel
def t189960 : CertTree := (.conflictDup 4 7 7 11)
theorem t189960_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,11,13,2,7,5] [] [] t189960 = true := by
  decide +kernel
def t189959 : CertTree := (.conflictDup 0 3 5 7)
theorem t189959_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,11,0,2,7,5] [] [] t189959 = true := by
  decide +kernel
def t189958 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189958_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,11,0,2,7,5] [13] [] t189958 = true := by
  decide +kernel
def t163929 : CertTree := (.branch false t189961 [(2,t189962),(7,t189963)])
theorem t163929_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,0,2,7,5] [] [] t163929 = true := by
  dsimp only [t163929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189961_ok,t189962_ok,t189963_ok]
  decide +kernel
def t163928 : CertTree := (.branch false t189958 [(2,t189959),(7,t189960)])
theorem t163928_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,0,2,7,5] [] [] t163928 = true := by
  dsimp only [t163928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189958_ok,t189959_ok,t189960_ok]
  decide +kernel
def t126475 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126475_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,11,2,7,5] [] [] t126475 = true := by
  decide +kernel
def t126474 : CertTree := (.advance 9 11 t163929)
theorem t126474_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,0,2,7,5] [] [] t126474 = true := by
  dsimp only [t126474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163929_ok]
  decide +kernel
def t126473 : CertTree := (.conflictDup 1 3 8 11)
theorem t126473_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,0,2,7,5] [] [] t126473 = true := by
  decide +kernel
def t126472 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126472_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,0,2,7,5] [11] [] t126472 = true := by
  decide +kernel
def t126471 : CertTree := (.dual 5 [(1,p 0x1e39cc24318818c2),(1,p 0x3c739818c6),(1,p 0x39ce)] [])
theorem t126471_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,11,2,7,5] [] [] t126471 = true := by
  decide +kernel
def t126470 : CertTree := (.advance 9 11 t163928)
theorem t126470_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,0,2,7,5] [] [] t126470 = true := by
  dsimp only [t126470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163928_ok]
  decide +kernel
def t126469 : CertTree := (.conflictDup 1 3 8 11)
theorem t126469_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,0,2,7,5] [] [] t126469 = true := by
  decide +kernel
def t126468 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t126468_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,0,2,7,5] [11] [] t126468 = true := by
  decide +kernel
def t126467 : CertTree := (.conflictDup 4 6 7 9)
theorem t126467_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,8,11,2,10,5] [] [] t126467 = true := by
  decide +kernel
def t126466 : CertTree := (.conflictDup 0 3 9 11)
theorem t126466_ok : checkTreeNode 12 85 12 [1,3,11,9,7,6,8,0,2,10,5] [] [] t126466 = true := by
  decide +kernel
def t126465 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t126465_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,8,0,2,10,5] [11] [] t126465 = true := by
  decide +kernel
def t89406 : CertTree := (.conflictDup 7 9 9 11)
theorem t89406_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,10,2,7,5] [] [] t89406 = true := by
  decide +kernel
def t89405 : CertTree := (.branch false t126472 [(2,t126473),(4,t126474),(7,t126475)])
theorem t89405_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,0,2,7,5] [] [] t89405 = true := by
  dsimp only [t89405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126472_ok,t126473_ok,t126474_ok,t126475_ok]
  decide +kernel
def t89404 : CertTree := (.branch false t126468 [(2,t126469),(6,t126470),(7,t126471)])
theorem t89404_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,0,2,7,5] [] [] t89404 = true := by
  dsimp only [t89404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126468_ok,t126469_ok,t126470_ok,t126471_ok]
  decide +kernel
def t89403 : CertTree := (.conflictDup 0 3 8 11)
theorem t89403_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,0,2,7,5] [] [] t89403 = true := by
  decide +kernel
def t89402 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t89402_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,0,2,7,5] [10] [] t89402 = true := by
  decide +kernel
def t89401 : CertTree := (.conflictDup 3 5 8 11)
theorem t89401_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,0,2,10,5] [] [] t89401 = true := by
  decide +kernel
def t89400 : CertTree := (.conflictDup 3 5 6 8)
theorem t89400_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,10,2,0,5] [] [] t89400 = true := by
  decide +kernel
def t89399 : CertTree := (.conflictDup 1 3 5 7)
theorem t89399_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,7,0,2,0,5] [] [] t89399 = true := by
  decide +kernel
def t89398 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89398_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,7,0,2,0,5] [10] [] t89398 = true := by
  decide +kernel
def t89397 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t89397_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,10,2,9,5] [] [] t89397 = true := by
  decide +kernel
def t89396 : CertTree := (.conflictDup 4 6 8 11)
theorem t89396_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,7,0,2,9,5] [] [] t89396 = true := by
  decide +kernel
def t89395 : CertTree := (.conflictDup 0 3 9 11)
theorem t89395_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,7,0,2,9,5] [] [] t89395 = true := by
  decide +kernel
def t89394 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89394_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,7,0,2,9,5] [10] [] t89394 = true := by
  decide +kernel
def t89393 : CertTree := (.conflictDup 4 6 9 11)
theorem t89393_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,0,2,10,5] [] [] t89393 = true := by
  decide +kernel
def t89392 : CertTree := (.conflictDup 3 5 6 8)
theorem t89392_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,10,2,0,5] [] [] t89392 = true := by
  decide +kernel
def t89391 : CertTree := (.conflictDup 1 3 5 7)
theorem t89391_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,7,0,2,0,5] [] [] t89391 = true := by
  decide +kernel
def t89390 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89390_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,7,0,2,0,5] [10] [] t89390 = true := by
  decide +kernel
def t89389 : CertTree := (.branch false t126465 [(2,t126466),(7,t126467)])
theorem t89389_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,0,2,10,5] [] [] t89389 = true := by
  dsimp only [t89389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126465_ok,t126466_ok,t126467_ok]
  decide +kernel
def t89388 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89388_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,10,2,0,5] [] [] t89388 = true := by
  decide +kernel
def t89387 : CertTree := (.conflictDup 0 3 5 7)
theorem t89387_ok : checkTreeNode 12 85 11 [1,3,10,9,7,6,8,0,2,0,5] [] [] t89387 = true := by
  decide +kernel
def t89386 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89386_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,8,0,2,0,5] [10] [] t89386 = true := by
  decide +kernel
def t89385 : CertTree := (.conflictDup 3 6 7 10)
theorem t89385_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,10,2,9,5] [] [] t89385 = true := by
  decide +kernel
def t89384 : CertTree := (.conflictDup 5 7 8 11)
theorem t89384_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,0,2,9,5] [] [] t89384 = true := by
  decide +kernel
def t89383 : CertTree := (.conflictDup 0 3 9 11)
theorem t89383_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,0,2,9,5] [] [] t89383 = true := by
  decide +kernel
def t89382 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89382_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,0,2,9,5] [10] [] t89382 = true := by
  decide +kernel
def t89381 : CertTree := (.conflictDup 3 5 9 11)
theorem t89381_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,9,2,10,5] [] [] t89381 = true := by
  decide +kernel
def t89380 : CertTree := (.conflictDup 3 6 6 9)
theorem t89380_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,9,2,0,5] [] [] t89380 = true := by
  decide +kernel
def t89379 : CertTree := (.conflictDup 1 3 4 6)
theorem t89379_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,9,2,0,5] [] [] t89379 = true := by
  decide +kernel
def t89378 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t89378_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,9,2,0,5] [10] [] t89378 = true := by
  decide +kernel
def t89377 : CertTree := (.conflictDup 4 6 9 11)
theorem t89377_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,0,2,10,5] [] [] t89377 = true := by
  decide +kernel
def t89376 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89376_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,10,2,0,5] [] [] t89376 = true := by
  decide +kernel
def t89375 : CertTree := (.conflictDup 0 3 5 7)
theorem t89375_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,8,0,2,0,5] [] [] t89375 = true := by
  decide +kernel
def t89374 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89374_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,0,2,0,5] [10] [] t89374 = true := by
  decide +kernel
def t53394 : CertTree := (.branch false t89402 [(2,t89403),(4,t89404),(6,t89405),(7,t89406)])
theorem t53394_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,2,7,5] [] [] t53394 = true := by
  dsimp only [t53394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89402_ok,t89403_ok,t89404_ok,t89405_ok,t89406_ok]
  decide +kernel
def t53393 : CertTree := (.conflictDup 4 6 9 11)
theorem t53393_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,0,2,9,5] [] [] t53393 = true := by
  decide +kernel
def t53392 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53392_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,9,2,0,5] [] [] t53392 = true := by
  decide +kernel
def t53391 : CertTree := (.branch false t89398 [(2,t89399),(7,t89400),(9,t89401)])
theorem t53391_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,7,0,2,0,5] [] [] t53391 = true := by
  dsimp only [t53391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89398_ok,t89399_ok,t89400_ok,t89401_ok]
  decide +kernel
def t53390 : CertTree := (.conflictDup 0 3 5 7)
theorem t53390_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,7,0,2,0,5] [] [] t53390 = true := by
  decide +kernel
def t53389 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53389_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,7,0,2,0,5] [9] [] t53389 = true := by
  decide +kernel
def t53388 : CertTree := (.branch false t89394 [(2,t89395),(4,t89396),(7,t89397)])
theorem t53388_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,0,2,9,5] [] [] t53388 = true := by
  dsimp only [t53388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89394_ok,t89395_ok,t89396_ok,t89397_ok]
  decide +kernel
def t53387 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53387_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,9,2,0,5] [] [] t53387 = true := by
  decide +kernel
def t53386 : CertTree := (.branch false t89390 [(2,t89391),(7,t89392),(9,t89393)])
theorem t53386_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,7,0,2,0,5] [] [] t53386 = true := by
  dsimp only [t53386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89390_ok,t89391_ok,t89392_ok,t89393_ok]
  decide +kernel
def t53385 : CertTree := (.conflictDup 0 3 5 7)
theorem t53385_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,7,0,2,0,5] [] [] t53385 = true := by
  decide +kernel
def t53384 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53384_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,7,0,2,0,5] [9] [] t53384 = true := by
  decide +kernel
def t53383 : CertTree := (.conflictDup 5 7 9 11)
theorem t53383_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,0,2,9,5] [] [] t53383 = true := by
  decide +kernel
def t53382 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53382_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,9,2,0,5] [] [] t53382 = true := by
  decide +kernel
def t53381 : CertTree := (.branch false t89386 [(2,t89387),(7,t89388),(9,t89389)])
theorem t53381_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,8,0,2,0,5] [] [] t53381 = true := by
  dsimp only [t53381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89386_ok,t89387_ok,t89388_ok,t89389_ok]
  decide +kernel
def t53380 : CertTree := (.conflictDup 0 3 4 6)
theorem t53380_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,8,0,2,0,5] [] [] t53380 = true := by
  decide +kernel
def t53379 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53379_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,8,0,2,0,5] [9] [] t53379 = true := by
  decide +kernel
def t53378 : CertTree := (.branch false t89382 [(2,t89383),(6,t89384),(7,t89385)])
theorem t53378_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,0,2,9,5] [] [] t53378 = true := by
  dsimp only [t53378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89382_ok,t89383_ok,t89384_ok,t89385_ok]
  decide +kernel
def t53377 : CertTree := (.branch false t89378 [(2,t89379),(6,t89380),(9,t89381)])
theorem t53377_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,9,2,0,5] [] [] t53377 = true := by
  dsimp only [t53377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89378_ok,t89379_ok,t89380_ok,t89381_ok]
  decide +kernel
def t53376 : CertTree := (.conflictDup 3 5 5 7)
theorem t53376_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,9,0,2,0,5] [] [] t53376 = true := by
  decide +kernel
def t53375 : CertTree := (.conflictDup 0 3 4 6)
theorem t53375_ok : checkTreeNode 12 85 10 [1,3,9,8,7,6,0,0,2,0,5] [] [] t53375 = true := by
  decide +kernel
def t53374 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53374_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,0,2,0,5] [9] [] t53374 = true := by
  decide +kernel
def t53373 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53373_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,9,2,8,5] [] [] t53373 = true := by
  decide +kernel
def t53372 : CertTree := (.conflictDup 5 7 8 11)
theorem t53372_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,9,0,2,8,5] [] [] t53372 = true := by
  decide +kernel
def t53371 : CertTree := (.conflictDup 4 6 8 11)
theorem t53371_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,0,0,2,8,5] [] [] t53371 = true := by
  decide +kernel
def t53370 : CertTree := (.conflictDup 0 3 9 11)
theorem t53370_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,0,0,2,8,5] [] [] t53370 = true := by
  decide +kernel
def t53369 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53369_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,0,2,8,5] [9] [] t53369 = true := by
  decide +kernel
def t53368 : CertTree := (.conflictDup 5 7 9 11)
theorem t53368_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,0,2,9,5] [] [] t53368 = true := by
  decide +kernel
def t53367 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53367_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,9,2,0,5] [] [] t53367 = true := by
  decide +kernel
def t53366 : CertTree := (.branch false t89374 [(2,t89375),(7,t89376),(9,t89377)])
theorem t53366_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,8,0,2,0,5] [] [] t53366 = true := by
  dsimp only [t53366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89374_ok,t89375_ok,t89376_ok,t89377_ok]
  decide +kernel
def t53365 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t53365_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,8,0,2,0,5] [] [] t53365 = true := by
  decide +kernel
def t53364 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53364_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,0,2,0,5] [9] [] t53364 = true := by
  decide +kernel
def t53363 : CertTree := (.conflictDup 4 6 9 11)
theorem t53363_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,0,2,9,5] [] [] t53363 = true := by
  decide +kernel
def t53362 : CertTree := (.dual 13 [(1,p 0x5cb5245a904c939839ca2c418820c2),(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t53362_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,9,2,0,5] [] [] t53362 = true := by
  decide +kernel
def t53361 : CertTree := (.conflictDup 3 5 5 7)
theorem t53361_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,9,0,2,0,5] [] [] t53361 = true := by
  decide +kernel
def t53360 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t53360_ok : checkTreeNode 12 85 10 [1,3,9,7,8,6,0,0,2,0,5] [] [] t53360 = true := by
  decide +kernel
def t53359 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53359_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,0,2,0,5] [9] [] t53359 = true := by
  decide +kernel
def t28364 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t28364_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,8,2,7,5] [] [] t28364 = true := by
  decide +kernel
def t28363 : CertTree := (.conflictDup 5 7 8 11)
theorem t28363_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,0,2,7,5] [] [] t28363 = true := by
  decide +kernel
def t28362 : CertTree := (.conflictDup 4 6 8 11)
theorem t28362_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,0,2,7,5] [] [] t28362 = true := by
  decide +kernel
def t28361 : CertTree := (.advance 8 10 t53394)
theorem t28361_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,0,2,7,5] [] [] t28361 = true := by
  dsimp only [t28361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53394_ok]
  decide +kernel
def t28360 : CertTree := (.conflictDup 0 3 9 11)
theorem t28360_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,0,2,7,5] [] [] t28360 = true := by
  decide +kernel
def t28359 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t28359_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,2,7,5] [8] [] t28359 = true := by
  decide +kernel
def t28358 : CertTree := (.conflictDup 5 7 9 11)
theorem t28358_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,0,2,8,5] [] [] t28358 = true := by
  decide +kernel
def t28357 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28357_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,8,2,0,5] [] [] t28357 = true := by
  decide +kernel
def t28356 : CertTree := (.branch false t53389 [(2,t53390),(3,t53391),(7,t53392),(9,t53393)])
theorem t28356_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,7,0,2,0,5] [] [] t28356 = true := by
  dsimp only [t28356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53389_ok,t53390_ok,t53391_ok,t53392_ok,t53393_ok]
  decide +kernel
def t28355 : CertTree := (.branch false t53384 [(2,t53385),(4,t53386),(7,t53387),(9,t53388)])
theorem t28355_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,7,0,2,0,5] [] [] t28355 = true := by
  dsimp only [t28355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53384_ok,t53385_ok,t53386_ok,t53387_ok,t53388_ok]
  decide +kernel
def t28354 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e5a924c841c7962106)] [])
theorem t28354_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,7,0,2,0,5] [] [] t28354 = true := by
  decide +kernel
def t28353 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28353_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,7,0,2,0,5] [8] [] t28353 = true := by
  decide +kernel
def t28352 : CertTree := (.conflictDup 4 6 9 11)
theorem t28352_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,0,2,8,5] [] [] t28352 = true := by
  decide +kernel
def t28351 : CertTree := (.dual 10002 [(1111,p 0x172d4916a41324e60e728d2c418820c2),(556,p 0xb96a48b52098e730d24318818c2)] [])
theorem t28351_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,8,2,0,5] [] [] t28351 = true := by
  decide +kernel
def t28350 : CertTree := (.branch false t53379 [(2,t53380),(3,t53381),(7,t53382),(9,t53383)])
theorem t28350_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,8,0,2,0,5] [] [] t28350 = true := by
  dsimp only [t28350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53379_ok,t53380_ok,t53381_ok,t53382_ok,t53383_ok]
  decide +kernel
def t28349 : CertTree := (.branch false t53374 [(2,t53375),(6,t53376),(7,t53377),(9,t53378)])
theorem t28349_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,0,0,2,0,5] [] [] t28349 = true := by
  dsimp only [t28349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53374_ok,t53375_ok,t53376_ok,t53377_ok,t53378_ok]
  decide +kernel
def t28348 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t28348_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,0,0,2,0,5] [] [] t28348 = true := by
  decide +kernel
def t28347 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28347_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,0,2,0,5] [8] [] t28347 = true := by
  decide +kernel
def t28346 : CertTree := (.branch false t53369 [(2,t53370),(4,t53371),(6,t53372),(7,t53373)])
theorem t28346_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,0,2,8,5] [] [] t28346 = true := by
  dsimp only [t28346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53369_ok,t53370_ok,t53371_ok,t53372_ok,t53373_ok]
  decide +kernel
def t28345 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28345_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,8,2,0,5] [] [] t28345 = true := by
  decide +kernel
def t28344 : CertTree := (.branch false t53364 [(2,t53365),(4,t53366),(7,t53367),(9,t53368)])
theorem t28344_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,8,0,2,0,5] [] [] t28344 = true := by
  dsimp only [t28344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53364_ok,t53365_ok,t53366_ok,t53367_ok,t53368_ok]
  decide +kernel
def t28343 : CertTree := (.branch false t53359 [(2,t53360),(6,t53361),(7,t53362),(9,t53363)])
theorem t28343_ok : checkTreeNode 12 85 9 [1,3,0,7,8,6,0,0,2,0,5] [] [] t28343 = true := by
  dsimp only [t28343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53359_ok,t53360_ok,t53361_ok,t53362_ok,t53363_ok]
  decide +kernel
def t28342 : CertTree := (.dual 9998 [(222,p 0x172d492eb9273111ca40c51852882942),(111,p 0x5cb524ba641cc3c72902946),(889,p 0x5cb524ba641cc3c62902946),(111,p 0x5cb524aa639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t28342_ok : checkTreeNode 12 85 9 [1,3,8,7,0,6,0,0,2,0,5] [] [] t28342 = true := by
  decide +kernel
def t28341 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28341_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,0,2,0,5] [8] [] t28341 = true := by
  decide +kernel
def t14302 : CertTree := (.branch false t28359 [(2,t28360),(3,t28361),(4,t28362),(6,t28363),(7,t28364)])
theorem t14302_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,0,2,7,5] [] [] t14302 = true := by
  dsimp only [t14302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28359_ok,t28360_ok,t28361_ok,t28362_ok,t28363_ok,t28364_ok]
  decide +kernel
def t14301 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d2c418820c2),(833,p 0x2e5a922d482641cc34d24418820c2),(278,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t14301_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,7,2,0,5] [] [] t14301 = true := by
  decide +kernel
def t14300 : CertTree := (.branch false t28353 [(2,t28354),(3,t28355),(4,t28356),(7,t28357),(9,t28358)])
theorem t14300_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,7,0,2,0,5] [] [] t14300 = true := by
  dsimp only [t14300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28353_ok,t28354_ok,t28355_ok,t28356_ok,t28357_ok,t28358_ok]
  decide +kernel
def t14299 : CertTree := (.branch false t28347 [(2,t28348),(3,t28349),(6,t28350),(7,t28351),(9,t28352)])
theorem t14299_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,0,0,2,0,5] [] [] t14299 = true := by
  dsimp only [t14299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28347_ok,t28348_ok,t28349_ok,t28350_ok,t28351_ok,t28352_ok]
  decide +kernel
def t14298 : CertTree := (.branch false t28341 [(2,t28342),(4,t28343),(6,t28344),(7,t28345),(9,t28346)])
theorem t14298_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,0,0,2,0,5] [] [] t14298 = true := by
  dsimp only [t14298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28341_ok,t28342_ok,t28343_ok,t28344_ok,t28345_ok,t28346_ok]
  decide +kernel
def t14297 : CertTree := (.dual 10000 [(270,p 0x2e5a925d728e62678e41862083102),(271,p 0x2e5a925d324e61e68c41842082102),(270,p 0x2e5a9255324e61e68a41842082102),(946,p 0xb96a4933c73986922106),(270,p 0x2e52924cf1ce61a2108)] [])
theorem t14297_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,0,0,2,0,5] [] [] t14297 = true := by
  decide +kernel
def t14296 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t14296_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,0,2,0,5] [7] [] t14296 = true := by
  decide +kernel
def t6591 : CertTree := (.branch false t14296 [(2,t14297),(3,t14298),(4,t14299),(6,t14300),(7,t14301),(9,t14302)])
theorem t6591_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,0,2,0,5] [] [] t6591 = true := by
  dsimp only [t6591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14296_ok,t14297_ok,t14298_ok,t14299_ok,t14300_ok,t14301_ok,t14302_ok]
  decide +kernel
end Pure12L85
