import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189957 : CertTree := (.conflictDup 3 6 7 11)
theorem t189957_ok : checkTreeNode 12 85 14 [1,3,0,10,6,11,8,13,2,7,5] [] [] t189957 = true := by
  decide +kernel
def t189956 : CertTree := (.conflictDup 0 3 4 6)
theorem t189956_ok : checkTreeNode 12 85 14 [1,3,13,10,6,11,8,0,2,7,5] [] [] t189956 = true := by
  decide +kernel
def t189955 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189955_ok : checkTreeNode 12 85 14 [1,3,0,10,6,11,8,0,2,7,5] [13] [] t189955 = true := by
  decide +kernel
def t189954 : CertTree := (.conflictDup 3 6 7 11)
theorem t189954_ok : checkTreeNode 12 85 14 [1,3,0,6,11,10,8,13,2,7,5] [] [] t189954 = true := by
  decide +kernel
def t189953 : CertTree := (.conflictDup 0 3 3 5)
theorem t189953_ok : checkTreeNode 12 85 14 [1,3,13,6,11,10,8,0,2,7,5] [] [] t189953 = true := by
  decide +kernel
def t189952 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189952_ok : checkTreeNode 12 85 14 [1,3,0,6,11,10,8,0,2,7,5] [13] [] t189952 = true := by
  decide +kernel
def t189951 : CertTree := (.conflictDup 3 6 7 11)
theorem t189951_ok : checkTreeNode 12 85 14 [1,3,0,6,10,11,8,13,2,7,5] [] [] t189951 = true := by
  decide +kernel
def t189950 : CertTree := (.conflictDup 2 4 5 7)
theorem t189950_ok : checkTreeNode 12 85 14 [1,3,13,6,10,11,8,0,2,7,5] [] [] t189950 = true := by
  decide +kernel
def t189949 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189949_ok : checkTreeNode 12 85 14 [1,3,0,6,10,11,8,0,2,7,5] [13] [] t189949 = true := by
  decide +kernel
def t189948 : CertTree := (.conflictDup 3 6 6 9)
theorem t189948_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,10,13,2,7,5] [] [] t189948 = true := by
  decide +kernel
def t189947 : CertTree := (.conflictDup 2 4 4 6)
theorem t189947_ok : checkTreeNode 12 85 14 [1,3,13,6,11,8,10,0,2,7,5] [] [] t189947 = true := by
  decide +kernel
def t189946 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189946_ok : checkTreeNode 12 85 14 [1,3,0,6,11,8,10,0,2,7,5] [13] [] t189946 = true := by
  decide +kernel
def t189945 : CertTree := (.conflictDup 3 6 6 8)
theorem t189945_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,11,13,2,7,5] [] [] t189945 = true := by
  decide +kernel
def t189944 : CertTree := (.conflictDup 2 4 5 7)
theorem t189944_ok : checkTreeNode 12 85 14 [1,3,13,6,10,8,11,0,2,7,5] [] [] t189944 = true := by
  decide +kernel
def t189943 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189943_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,11,0,2,7,5] [13] [] t189943 = true := by
  decide +kernel
def t163927 : CertTree := (.branch false t189955 [(2,t189956),(7,t189957)])
theorem t163927_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,8,0,2,7,5] [] [] t163927 = true := by
  dsimp only [t163927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189955_ok,t189956_ok,t189957_ok]
  decide +kernel
def t163926 : CertTree := (.branch false t189952 [(2,t189953),(7,t189954)])
theorem t163926_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,8,0,2,7,5] [] [] t163926 = true := by
  dsimp only [t163926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189952_ok,t189953_ok,t189954_ok]
  decide +kernel
def t163925 : CertTree := (.branch false t189949 [(2,t189950),(7,t189951)])
theorem t163925_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,8,0,2,7,5] [] [] t163925 = true := by
  dsimp only [t163925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189949_ok,t189950_ok,t189951_ok]
  decide +kernel
def t163924 : CertTree := (.branch false t189946 [(2,t189947),(7,t189948)])
theorem t163924_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,10,0,2,7,5] [] [] t163924 = true := by
  dsimp only [t163924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189946_ok,t189947_ok,t189948_ok]
  decide +kernel
def t163923 : CertTree := (.branch false t189943 [(2,t189944),(7,t189945)])
theorem t163923_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,11,0,2,7,5] [] [] t163923 = true := by
  dsimp only [t163923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189943_ok,t189944_ok,t189945_ok]
  decide +kernel
def t163922 : CertTree := (.conflictDup 4 7 7 11)
theorem t163922_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,7,12,2,8,5] [] [] t163922 = true := by
  decide +kernel
def t163921 : CertTree := (.conflictDup 1 3 8 11)
theorem t163921_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,7,0,2,8,5] [] [] t163921 = true := by
  decide +kernel
def t163920 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163920_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,7,0,2,8,5] [12] [] t163920 = true := by
  decide +kernel
def t163919 : CertTree := (.conflictDup 4 7 7 11)
theorem t163919_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,12,2,8,5] [] [] t163919 = true := by
  decide +kernel
def t163918 : CertTree := (.conflictDup 1 3 8 11)
theorem t163918_ok : checkTreeNode 12 85 13 [1,3,12,6,11,7,9,0,2,8,5] [] [] t163918 = true := by
  decide +kernel
def t163917 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163917_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,9,0,2,8,5] [12] [] t163917 = true := by
  decide +kernel
def t163916 : CertTree := (.conflictDup 7 9 9 11)
theorem t163916_ok : checkTreeNode 12 85 13 [1,3,0,6,7,8,10,12,2,9,5] [] [] t163916 = true := by
  decide +kernel
def t163915 : CertTree := (.conflictDup 0 3 8 11)
theorem t163915_ok : checkTreeNode 12 85 13 [1,3,12,6,7,8,10,0,2,9,5] [] [] t163915 = true := by
  decide +kernel
def t163914 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163914_ok : checkTreeNode 12 85 13 [1,3,0,6,7,8,10,0,2,9,5] [12] [] t163914 = true := by
  decide +kernel
def t126464 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t126464_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,11,2,7,5] [] [] t126464 = true := by
  decide +kernel
def t126463 : CertTree := (.advance 9 11 t163927)
theorem t126463_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,8,0,2,7,5] [] [] t126463 = true := by
  dsimp only [t126463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163927_ok]
  decide +kernel
def t126462 : CertTree := (.conflictDup 1 3 8 11)
theorem t126462_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,8,0,2,7,5] [] [] t126462 = true := by
  decide +kernel
def t126461 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126461_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,0,2,7,5] [11] [] t126461 = true := by
  decide +kernel
def t126460 : CertTree := (.conflictDup 4 6 7 9)
theorem t126460_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,11,2,10,5] [] [] t126460 = true := by
  decide +kernel
def t126459 : CertTree := (.conflictDup 0 3 9 11)
theorem t126459_ok : checkTreeNode 12 85 12 [1,3,11,8,6,7,9,0,2,10,5] [] [] t126459 = true := by
  decide +kernel
def t126458 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t126458_ok : checkTreeNode 12 85 12 [1,3,0,8,6,7,9,0,2,10,5] [11] [] t126458 = true := by
  decide +kernel
def t126457 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126457_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,11,2,7,5] [] [] t126457 = true := by
  decide +kernel
def t126456 : CertTree := (.advance 9 11 t163926)
theorem t126456_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,8,0,2,7,5] [] [] t126456 = true := by
  dsimp only [t126456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163926_ok]
  decide +kernel
def t126455 : CertTree := (.conflictDup 1 3 8 11)
theorem t126455_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,8,0,2,7,5] [] [] t126455 = true := by
  decide +kernel
def t126454 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126454_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,8,0,2,7,5] [11] [] t126454 = true := by
  decide +kernel
def t126453 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t126453_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,11,2,7,5] [] [] t126453 = true := by
  decide +kernel
def t126452 : CertTree := (.advance 9 11 t163925)
theorem t126452_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,8,0,2,7,5] [] [] t126452 = true := by
  dsimp only [t126452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163925_ok]
  decide +kernel
def t126451 : CertTree := (.conflictDup 1 3 8 11)
theorem t126451_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,8,0,2,7,5] [] [] t126451 = true := by
  decide +kernel
def t126450 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126450_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,8,0,2,7,5] [11] [] t126450 = true := by
  decide +kernel
def t126449 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126449_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,11,2,7,5] [] [] t126449 = true := by
  decide +kernel
def t126448 : CertTree := (.advance 9 11 t163924)
theorem t126448_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,10,0,2,7,5] [] [] t126448 = true := by
  dsimp only [t126448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163924_ok]
  decide +kernel
def t126447 : CertTree := (.conflictDup 1 3 8 11)
theorem t126447_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,10,0,2,7,5] [] [] t126447 = true := by
  decide +kernel
def t126446 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126446_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,10,0,2,7,5] [11] [] t126446 = true := by
  decide +kernel
def t126445 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t126445_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,11,2,7,5] [] [] t126445 = true := by
  decide +kernel
def t126444 : CertTree := (.advance 9 11 t163923)
theorem t126444_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,11,0,2,7,5] [] [] t126444 = true := by
  dsimp only [t126444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163923_ok]
  decide +kernel
def t126443 : CertTree := (.conflictDup 1 3 8 11)
theorem t126443_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,0,0,2,7,5] [] [] t126443 = true := by
  decide +kernel
def t126442 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t126442_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,0,0,2,7,5] [11] [] t126442 = true := by
  decide +kernel
def t126441 : CertTree := (.conflictDup 7 9 9 11)
theorem t126441_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,11,2,8,5] [] [] t126441 = true := by
  decide +kernel
def t126440 : CertTree := (.branch false t163920 [(2,t163921),(7,t163922)])
theorem t126440_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,7,0,2,8,5] [] [] t126440 = true := by
  dsimp only [t126440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163920_ok,t163921_ok,t163922_ok]
  decide +kernel
def t126439 : CertTree := (.conflictDup 0 3 8 11)
theorem t126439_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,7,0,2,8,5] [] [] t126439 = true := by
  decide +kernel
def t126438 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126438_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,7,0,2,8,5] [11] [] t126438 = true := by
  decide +kernel
def t126437 : CertTree := (.conflictDup 7 9 9 11)
theorem t126437_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,11,2,8,5] [] [] t126437 = true := by
  decide +kernel
def t126436 : CertTree := (.branch false t163917 [(2,t163918),(7,t163919)])
theorem t126436_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,9,0,2,8,5] [] [] t126436 = true := by
  dsimp only [t126436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163917_ok,t163918_ok,t163919_ok]
  decide +kernel
def t126435 : CertTree := (.conflictDup 0 3 8 11)
theorem t126435_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,9,0,2,8,5] [] [] t126435 = true := by
  decide +kernel
def t126434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126434_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,9,0,2,8,5] [11] [] t126434 = true := by
  decide +kernel
def t126433 : CertTree := (.branch false t163914 [(2,t163915),(7,t163916)])
theorem t126433_ok : checkTreeNode 12 85 12 [1,3,0,6,7,8,10,0,2,9,5] [] [] t126433 = true := by
  dsimp only [t126433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163914_ok,t163915_ok,t163916_ok]
  decide +kernel
def t89373 : CertTree := (.conflictDup 7 9 9 11)
theorem t89373_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,10,2,7,5] [] [] t89373 = true := by
  decide +kernel
def t89372 : CertTree := (.dual 9 [(1,p 0xa92838b1c318818c2),(2,p 0x12840b1c318818c2)] [])
theorem t89372_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,0,2,7,5] [] [] t89372 = true := by
  decide +kernel
def t89371 : CertTree := (.branch false t126461 [(2,t126462),(5,t126463),(7,t126464)])
theorem t89371_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,0,2,7,5] [] [] t89371 = true := by
  dsimp only [t89371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126461_ok,t126462_ok,t126463_ok,t126464_ok]
  decide +kernel
def t89370 : CertTree := (.conflictDup 0 3 8 11)
theorem t89370_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,0,2,7,5] [] [] t89370 = true := by
  decide +kernel
def t89369 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89369_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,0,2,7,5] [10] [] t89369 = true := by
  decide +kernel
def t89368 : CertTree := (.conflictDup 4 6 9 11)
theorem t89368_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,0,2,10,5] [] [] t89368 = true := by
  decide +kernel
def t89367 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89367_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,10,2,0,5] [] [] t89367 = true := by
  decide +kernel
def t89366 : CertTree := (.conflictDup 0 4 4 7)
theorem t89366_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,7,0,2,0,5] [] [] t89366 = true := by
  decide +kernel
def t89365 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89365_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,7,0,2,0,5] [10] [] t89365 = true := by
  decide +kernel
def t89364 : CertTree := (.conflictDup 4 7 7 10)
theorem t89364_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,10,2,9,5] [] [] t89364 = true := by
  decide +kernel
def t89363 : CertTree := (.conflictDup 3 5 8 11)
theorem t89363_ok : checkTreeNode 12 85 11 [1,3,0,10,6,7,8,0,2,9,5] [] [] t89363 = true := by
  decide +kernel
def t89362 : CertTree := (.conflictDup 0 3 9 11)
theorem t89362_ok : checkTreeNode 12 85 11 [1,3,10,0,6,7,8,0,2,9,5] [] [] t89362 = true := by
  decide +kernel
def t89361 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t89361_ok : checkTreeNode 12 85 11 [1,3,0,0,6,7,8,0,2,9,5] [10] [] t89361 = true := by
  decide +kernel
def t89360 : CertTree := (.branch false t126458 [(2,t126459),(7,t126460)])
theorem t89360_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,0,2,10,5] [] [] t89360 = true := by
  dsimp only [t89360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126458_ok,t126459_ok,t126460_ok]
  decide +kernel
def t89359 : CertTree := (.conflictDup 3 6 6 9)
theorem t89359_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,10,2,0,5] [] [] t89359 = true := by
  decide +kernel
def t89358 : CertTree := (.conflictDup 0 4 4 7)
theorem t89358_ok : checkTreeNode 12 85 11 [1,3,10,8,6,7,9,0,2,0,5] [] [] t89358 = true := by
  decide +kernel
def t89357 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89357_ok : checkTreeNode 12 85 11 [1,3,0,8,6,7,9,0,2,0,5] [10] [] t89357 = true := by
  decide +kernel
def t89356 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t89356_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,10,2,9,5] [] [] t89356 = true := by
  decide +kernel
def t89355 : CertTree := (.conflictDup 4 6 8 11)
theorem t89355_ok : checkTreeNode 12 85 11 [1,3,0,7,6,10,8,0,2,9,5] [] [] t89355 = true := by
  decide +kernel
def t89354 : CertTree := (.conflictDup 0 3 9 11)
theorem t89354_ok : checkTreeNode 12 85 11 [1,3,10,7,6,0,8,0,2,9,5] [] [] t89354 = true := by
  decide +kernel
def t89353 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89353_ok : checkTreeNode 12 85 11 [1,3,0,7,6,0,8,0,2,9,5] [10] [] t89353 = true := by
  decide +kernel
def t89352 : CertTree := (.conflictDup 5 7 8 11)
theorem t89352_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,0,2,10,5] [] [] t89352 = true := by
  decide +kernel
def t89351 : CertTree := (.conflictDup 3 6 6 9)
theorem t89351_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,10,2,0,5] [] [] t89351 = true := by
  decide +kernel
def t89350 : CertTree := (.conflictDup 2 4 5 7)
theorem t89350_ok : checkTreeNode 12 85 11 [1,3,10,7,6,8,9,0,2,0,5] [] [] t89350 = true := by
  decide +kernel
def t89349 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89349_ok : checkTreeNode 12 85 11 [1,3,0,7,6,8,9,0,2,0,5] [10] [] t89349 = true := by
  decide +kernel
def t89348 : CertTree := (.conflictDup 7 9 9 11)
theorem t89348_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,10,2,7,5] [] [] t89348 = true := by
  decide +kernel
def t89347 : CertTree := (.branch false t126454 [(2,t126455),(4,t126456),(7,t126457)])
theorem t89347_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,8,0,2,7,5] [] [] t89347 = true := by
  dsimp only [t89347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126454_ok,t126455_ok,t126456_ok,t126457_ok]
  decide +kernel
def t89346 : CertTree := (.branch false t126450 [(2,t126451),(5,t126452),(7,t126453)])
theorem t89346_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,8,0,2,7,5] [] [] t89346 = true := by
  dsimp only [t89346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126450_ok,t126451_ok,t126452_ok,t126453_ok]
  decide +kernel
def t89345 : CertTree := (.conflictDup 0 3 8 11)
theorem t89345_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,8,0,2,7,5] [] [] t89345 = true := by
  decide +kernel
def t89344 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t89344_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,8,0,2,7,5] [10] [] t89344 = true := by
  decide +kernel
def t89343 : CertTree := (.conflictDup 7 9 9 11)
theorem t89343_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,10,2,7,5] [] [] t89343 = true := by
  decide +kernel
def t89342 : CertTree := (.branch false t126446 [(2,t126447),(4,t126448),(7,t126449)])
theorem t89342_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,10,0,2,7,5] [] [] t89342 = true := by
  dsimp only [t89342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126446_ok,t126447_ok,t126448_ok,t126449_ok]
  decide +kernel
def t89341 : CertTree := (.branch false t126442 [(2,t126443),(6,t126444),(7,t126445)])
theorem t89341_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,0,0,2,7,5] [] [] t89341 = true := by
  dsimp only [t89341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126442_ok,t126443_ok,t126444_ok,t126445_ok]
  decide +kernel
def t89340 : CertTree := (.conflictDup 0 3 8 11)
theorem t89340_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,0,0,2,7,5] [] [] t89340 = true := by
  decide +kernel
def t89339 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t89339_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,0,0,2,7,5] [10] [] t89339 = true := by
  decide +kernel
def t89338 : CertTree := (.branch false t126438 [(2,t126439),(4,t126440),(7,t126441)])
theorem t89338_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,7,0,2,8,5] [] [] t89338 = true := by
  dsimp only [t89338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126438_ok,t126439_ok,t126440_ok,t126441_ok]
  decide +kernel
def t89337 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t89337_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,10,2,9,5] [] [] t89337 = true := by
  decide +kernel
def t89336 : CertTree := (.conflictDup 3 5 8 11)
theorem t89336_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,7,0,2,9,5] [] [] t89336 = true := by
  decide +kernel
def t89335 : CertTree := (.conflictDup 0 3 9 11)
theorem t89335_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,7,0,2,9,5] [] [] t89335 = true := by
  decide +kernel
def t89334 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89334_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,7,0,2,9,5] [10] [] t89334 = true := by
  decide +kernel
def t89333 : CertTree := (.branch false t126434 [(2,t126435),(4,t126436),(7,t126437)])
theorem t89333_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,9,0,2,8,5] [] [] t89333 = true := by
  dsimp only [t89333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126434_ok,t126435_ok,t126436_ok,t126437_ok]
  decide +kernel
def t89332 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t89332_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,10,2,9,5] [] [] t89332 = true := by
  decide +kernel
def t89331 : CertTree := (.conflictDup 3 5 8 11)
theorem t89331_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,8,0,2,9,5] [] [] t89331 = true := by
  decide +kernel
def t89330 : CertTree := (.conflictDup 0 3 9 11)
theorem t89330_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,8,0,2,9,5] [] [] t89330 = true := by
  decide +kernel
def t89329 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89329_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,8,0,2,9,5] [10] [] t89329 = true := by
  decide +kernel
def t89328 : CertTree := (.conflictDup 4 6 9 11)
theorem t89328_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,0,2,10,5] [] [] t89328 = true := by
  decide +kernel
def t89327 : CertTree := (.conflictDup 3 6 6 9)
theorem t89327_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,10,2,0,5] [] [] t89327 = true := by
  decide +kernel
def t89326 : CertTree := (.conflictDup 2 4 5 7)
theorem t89326_ok : checkTreeNode 12 85 11 [1,3,10,6,8,7,9,0,2,0,5] [] [] t89326 = true := by
  decide +kernel
def t89325 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89325_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,9,0,2,0,5] [10] [] t89325 = true := by
  decide +kernel
def t89324 : CertTree := (.conflictDup 3 6 7 10)
theorem t89324_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,10,2,9,5] [] [] t89324 = true := by
  decide +kernel
def t89323 : CertTree := (.advance 8 10 t126433)
theorem t89323_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,10,0,2,9,5] [] [] t89323 = true := by
  dsimp only [t89323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126433_ok]
  decide +kernel
def t89322 : CertTree := (.conflictDup 0 3 9 11)
theorem t89322_ok : checkTreeNode 12 85 11 [1,3,10,6,7,8,0,0,2,9,5] [] [] t89322 = true := by
  decide +kernel
def t89321 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t89321_ok : checkTreeNode 12 85 11 [1,3,0,6,7,8,0,0,2,9,5] [10] [] t89321 = true := by
  decide +kernel
def t53358 : CertTree := (.branch false t89369 [(2,t89370),(3,t89371),(5,t89372),(7,t89373)])
theorem t53358_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,0,2,7,5] [] [] t53358 = true := by
  dsimp only [t53358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89369_ok,t89370_ok,t89371_ok,t89372_ok,t89373_ok]
  decide +kernel
def t53357 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t53357_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,9,2,8,5] [] [] t53357 = true := by
  decide +kernel
def t53356 : CertTree := (.conflictDup 4 6 8 11)
theorem t53356_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,7,0,2,8,5] [] [] t53356 = true := by
  decide +kernel
def t53355 : CertTree := (.conflictDup 3 5 8 11)
theorem t53355_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,7,0,2,8,5] [] [] t53355 = true := by
  decide +kernel
def t53354 : CertTree := (.conflictDup 0 3 9 11)
theorem t53354_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,7,0,2,8,5] [] [] t53354 = true := by
  decide +kernel
def t53353 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53353_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,7,0,2,8,5] [9] [] t53353 = true := by
  decide +kernel
def t53352 : CertTree := (.conflictDup 4 6 9 11)
theorem t53352_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,0,2,9,5] [] [] t53352 = true := by
  decide +kernel
def t53351 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53351_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,9,2,0,5] [] [] t53351 = true := by
  decide +kernel
def t53350 : CertTree := (.conflictDup 3 5 5 7)
theorem t53350_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,7,0,2,0,5] [] [] t53350 = true := by
  decide +kernel
def t53349 : CertTree := (.dual 40 [(1,p 0xb96a4972d0712830941478e41872083902),(4,p 0xb96a4932507162106),(4,p 0xb96a4932107162106)] [])
theorem t53349_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,7,0,2,0,5] [] [] t53349 = true := by
  decide +kernel
def t53348 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53348_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,7,0,2,0,5] [9] [] t53348 = true := by
  decide +kernel
def t53347 : CertTree := (.conflictDup 3 5 9 11)
theorem t53347_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,0,2,9,5] [] [] t53347 = true := by
  decide +kernel
def t53346 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t53346_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,9,2,0,5] [] [] t53346 = true := by
  decide +kernel
def t53345 : CertTree := (.branch false t89365 [(2,t89366),(7,t89367),(9,t89368)])
theorem t53345_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,7,0,2,0,5] [] [] t53345 = true := by
  dsimp only [t53345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89365_ok,t89366_ok,t89367_ok,t89368_ok]
  decide +kernel
def t53344 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53344_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,7,0,2,0,5] [] [] t53344 = true := by
  decide +kernel
def t53343 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53343_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,7,0,2,0,5] [9] [] t53343 = true := by
  decide +kernel
def t53342 : CertTree := (.branch false t89361 [(2,t89362),(3,t89363),(7,t89364)])
theorem t53342_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,0,2,9,5] [] [] t53342 = true := by
  dsimp only [t53342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89361_ok,t89362_ok,t89363_ok,t89364_ok]
  decide +kernel
def t53341 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t53341_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,9,2,0,5] [] [] t53341 = true := by
  decide +kernel
def t53340 : CertTree := (.conflictDup 3 5 5 7)
theorem t53340_ok : checkTreeNode 12 85 10 [1,3,0,9,6,7,8,0,2,0,5] [] [] t53340 = true := by
  decide +kernel
def t53339 : CertTree := (.conflictDup 0 3 4 6)
theorem t53339_ok : checkTreeNode 12 85 10 [1,3,9,0,6,7,8,0,2,0,5] [] [] t53339 = true := by
  decide +kernel
def t53338 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53338_ok : checkTreeNode 12 85 10 [1,3,0,0,6,7,8,0,2,0,5] [9] [] t53338 = true := by
  decide +kernel
def t53337 : CertTree := (.conflictDup 3 5 9 11)
theorem t53337_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,0,2,9,5] [] [] t53337 = true := by
  decide +kernel
def t53336 : CertTree := (.dual 10003 [(492,p 0xb96a48b520b94730939439c834618830c2),(492,p 0x5cb5245a904c839839ca2c418820c2),(655,p 0xb96a48739c18c6)] [])
theorem t53336_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,9,2,0,5] [] [] t53336 = true := by
  decide +kernel
def t53335 : CertTree := (.branch false t89357 [(2,t89358),(7,t89359),(9,t89360)])
theorem t53335_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,9,0,2,0,5] [] [] t53335 = true := by
  dsimp only [t53335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89357_ok,t89358_ok,t89359_ok,t89360_ok]
  decide +kernel
def t53334 : CertTree := (.conflictDup 0 3 4 6)
theorem t53334_ok : checkTreeNode 12 85 10 [1,3,9,8,6,7,0,0,2,0,5] [] [] t53334 = true := by
  decide +kernel
def t53333 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53333_ok : checkTreeNode 12 85 10 [1,3,0,8,6,7,0,0,2,0,5] [9] [] t53333 = true := by
  decide +kernel
def t53332 : CertTree := (.branch false t89353 [(2,t89354),(5,t89355),(7,t89356)])
theorem t53332_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,0,2,9,5] [] [] t53332 = true := by
  dsimp only [t53332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89353_ok,t89354_ok,t89355_ok,t89356_ok]
  decide +kernel
def t53331 : CertTree := (.dual 10001 [(641,p 0xb96a48b5205a8e4c8314398834518828c2),(513,p 0x5cb5245a902d4726398a2c418820c2),(384,p 0xb528318c)] [])
theorem t53331_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,9,2,0,5] [] [] t53331 = true := by
  decide +kernel
def t53330 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t53330_ok : checkTreeNode 12 85 10 [1,3,0,7,6,9,8,0,2,0,5] [] [] t53330 = true := by
  decide +kernel
def t53329 : CertTree := (.conflictDup 0 3 3 5)
theorem t53329_ok : checkTreeNode 12 85 10 [1,3,9,7,6,0,8,0,2,0,5] [] [] t53329 = true := by
  decide +kernel
def t53328 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53328_ok : checkTreeNode 12 85 10 [1,3,0,7,6,0,8,0,2,0,5] [9] [] t53328 = true := by
  decide +kernel
def t53327 : CertTree := (.conflictDup 4 6 9 11)
theorem t53327_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,0,2,9,5] [] [] t53327 = true := by
  decide +kernel
def t53326 : CertTree := (.dual 16 [(1,p 0xb96a48b520a92730739439c82c518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(1,p 0x5ca52439ce)] [])
theorem t53326_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,9,2,0,5] [] [] t53326 = true := by
  decide +kernel
def t53325 : CertTree := (.branch false t89349 [(2,t89350),(7,t89351),(9,t89352)])
theorem t53325_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,9,0,2,0,5] [] [] t53325 = true := by
  dsimp only [t53325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89349_ok,t89350_ok,t89351_ok,t89352_ok]
  decide +kernel
def t53324 : CertTree := (.conflictDup 0 3 3 5)
theorem t53324_ok : checkTreeNode 12 85 10 [1,3,9,7,6,8,0,0,2,0,5] [] [] t53324 = true := by
  decide +kernel
def t53323 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53323_ok : checkTreeNode 12 85 10 [1,3,0,7,6,8,0,0,2,0,5] [9] [] t53323 = true := by
  decide +kernel
def t53322 : CertTree := (.branch false t89344 [(2,t89345),(4,t89346),(5,t89347),(7,t89348)])
theorem t53322_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,8,0,2,7,5] [] [] t53322 = true := by
  dsimp only [t53322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89344_ok,t89345_ok,t89346_ok,t89347_ok,t89348_ok]
  decide +kernel
def t53321 : CertTree := (.branch false t89339 [(2,t89340),(4,t89341),(6,t89342),(7,t89343)])
theorem t53321_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,0,0,2,7,5] [] [] t53321 = true := by
  dsimp only [t53321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89339_ok,t89340_ok,t89341_ok,t89342_ok,t89343_ok]
  decide +kernel
def t53320 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t53320_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,9,2,8,5] [] [] t53320 = true := by
  decide +kernel
def t53319 : CertTree := (.advance 8 10 t89338)
theorem t53319_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,7,0,2,8,5] [] [] t53319 = true := by
  dsimp only [t53319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89338_ok]
  decide +kernel
def t53318 : CertTree := (.conflictDup 3 5 8 11)
theorem t53318_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,7,0,2,8,5] [] [] t53318 = true := by
  decide +kernel
def t53317 : CertTree := (.conflictDup 0 3 9 11)
theorem t53317_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,7,0,2,8,5] [] [] t53317 = true := by
  decide +kernel
def t53316 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53316_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,7,0,2,8,5] [9] [] t53316 = true := by
  decide +kernel
def t53315 : CertTree := (.branch false t89334 [(2,t89335),(4,t89336),(7,t89337)])
theorem t53315_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,0,2,9,5] [] [] t53315 = true := by
  dsimp only [t53315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89334_ok,t89335_ok,t89336_ok,t89337_ok]
  decide +kernel
def t53314 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53314_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,9,2,0,5] [] [] t53314 = true := by
  decide +kernel
def t53313 : CertTree := (.conflictDup 3 5 5 7)
theorem t53313_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,7,0,2,0,5] [] [] t53313 = true := by
  decide +kernel
def t53312 : CertTree := (.conflictDup 2 4 5 7)
theorem t53312_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,7,0,2,0,5] [] [] t53312 = true := by
  decide +kernel
def t53311 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53311_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,7,0,2,0,5] [9] [] t53311 = true := by
  decide +kernel
def t53310 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53310_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,9,2,8,5] [] [] t53310 = true := by
  decide +kernel
def t53309 : CertTree := (.advance 8 10 t89333)
theorem t53309_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,9,0,2,8,5] [] [] t53309 = true := by
  dsimp only [t53309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89333_ok]
  decide +kernel
def t53308 : CertTree := (.conflictDup 3 5 8 11)
theorem t53308_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,0,0,2,8,5] [] [] t53308 = true := by
  decide +kernel
def t53307 : CertTree := (.conflictDup 0 3 9 11)
theorem t53307_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,0,0,2,8,5] [] [] t53307 = true := by
  decide +kernel
def t53306 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53306_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,0,0,2,8,5] [9] [] t53306 = true := by
  decide +kernel
def t53305 : CertTree := (.branch false t89329 [(2,t89330),(4,t89331),(7,t89332)])
theorem t53305_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,0,2,9,5] [] [] t53305 = true := by
  dsimp only [t53305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89329_ok,t89330_ok,t89331_ok,t89332_ok]
  decide +kernel
def t53304 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53304_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,9,2,0,5] [] [] t53304 = true := by
  decide +kernel
def t53303 : CertTree := (.conflictDup 3 5 5 7)
theorem t53303_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,8,0,2,0,5] [] [] t53303 = true := by
  decide +kernel
def t53302 : CertTree := (.conflictDup 2 4 5 7)
theorem t53302_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,8,0,2,0,5] [] [] t53302 = true := by
  decide +kernel
def t53301 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53301_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,8,0,2,0,5] [9] [] t53301 = true := by
  decide +kernel
def t53300 : CertTree := (.conflictDup 3 5 9 11)
theorem t53300_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,0,2,9,5] [] [] t53300 = true := by
  decide +kernel
def t53299 : CertTree := (.dual 13 [(1,p 0x5cb5245a904c939839ca2c418820c2),(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t53299_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,9,2,0,5] [] [] t53299 = true := by
  decide +kernel
def t53298 : CertTree := (.branch false t89325 [(2,t89326),(7,t89327),(9,t89328)])
theorem t53298_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,9,0,2,0,5] [] [] t53298 = true := by
  dsimp only [t53298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89325_ok,t89326_ok,t89327_ok,t89328_ok]
  decide +kernel
def t53297 : CertTree := (.conflictDup 2 4 4 6)
theorem t53297_ok : checkTreeNode 12 85 10 [1,3,9,6,8,7,0,0,2,0,5] [] [] t53297 = true := by
  decide +kernel
def t53296 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53296_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,0,0,2,0,5] [9] [] t53296 = true := by
  decide +kernel
def t53295 : CertTree := (.branch false t89321 [(2,t89322),(6,t89323),(7,t89324)])
theorem t53295_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,0,2,9,5] [] [] t53295 = true := by
  dsimp only [t53295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89321_ok,t89322_ok,t89323_ok,t89324_ok]
  decide +kernel
def t53294 : CertTree := (.dual 16 [(1,p 0xb96a48b520a92730739439c82c518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(1,p 0x5ca52439ce)] [])
theorem t53294_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,9,2,0,5] [] [] t53294 = true := by
  decide +kernel
def t53293 : CertTree := (.dual 9 [(1,p 0x2e5a925ca41c4a0c2c518828c2)] [])
theorem t53293_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,9,0,2,0,5] [] [] t53293 = true := by
  decide +kernel
def t53292 : CertTree := (.conflictDup 2 4 4 6)
theorem t53292_ok : checkTreeNode 12 85 10 [1,3,9,6,7,8,0,0,2,0,5] [] [] t53292 = true := by
  decide +kernel
def t53291 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t53291_ok : checkTreeNode 12 85 10 [1,3,0,6,7,8,0,0,2,0,5] [9] [] t53291 = true := by
  decide +kernel
def t28340 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28340_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,8,2,7,5] [] [] t28340 = true := by
  decide +kernel
def t28339 : CertTree := (.advance 8 10 t53358)
theorem t28339_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,0,2,7,5] [] [] t28339 = true := by
  dsimp only [t28339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53358_ok]
  decide +kernel
def t28338 : CertTree := (.conflictDup 4 6 8 11)
theorem t28338_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,0,2,7,5] [] [] t28338 = true := by
  decide +kernel
def t28337 : CertTree := (.conflictDup 3 5 8 11)
theorem t28337_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,0,2,7,5] [] [] t28337 = true := by
  decide +kernel
def t28336 : CertTree := (.conflictDup 0 3 9 11)
theorem t28336_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,0,2,7,5] [] [] t28336 = true := by
  decide +kernel
def t28335 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t28335_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,2,7,5] [8] [] t28335 = true := by
  decide +kernel
def t28334 : CertTree := (.branch false t53353 [(2,t53354),(3,t53355),(5,t53356),(7,t53357)])
theorem t28334_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,0,2,8,5] [] [] t28334 = true := by
  dsimp only [t28334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53353_ok,t53354_ok,t53355_ok,t53356_ok,t53357_ok]
  decide +kernel
def t28333 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28333_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,8,2,0,5] [] [] t28333 = true := by
  decide +kernel
def t28332 : CertTree := (.branch false t53348 [(2,t53349),(3,t53350),(7,t53351),(9,t53352)])
theorem t28332_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,7,0,2,0,5] [] [] t28332 = true := by
  dsimp only [t28332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53348_ok,t53349_ok,t53350_ok,t53351_ok,t53352_ok]
  decide +kernel
def t28331 : CertTree := (.branch false t53343 [(2,t53344),(5,t53345),(7,t53346),(9,t53347)])
theorem t28331_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,7,0,2,0,5] [] [] t28331 = true := by
  dsimp only [t28331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53343_ok,t53344_ok,t53345_ok,t53346_ok,t53347_ok]
  decide +kernel
def t28330 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t28330_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,7,0,2,0,5] [] [] t28330 = true := by
  decide +kernel
def t28329 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28329_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,7,0,2,0,5] [8] [] t28329 = true := by
  decide +kernel
def t28328 : CertTree := (.conflictDup 4 6 9 11)
theorem t28328_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,0,2,8,5] [] [] t28328 = true := by
  decide +kernel
def t28327 : CertTree := (.dual 10002 [(1111,p 0x172d4916a41324e60e728d2c418820c2),(556,p 0xb96a48b52098e730d24318818c2)] [])
theorem t28327_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,8,2,0,5] [] [] t28327 = true := by
  decide +kernel
def t28326 : CertTree := (.branch false t53338 [(2,t53339),(3,t53340),(7,t53341),(9,t53342)])
theorem t28326_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,8,0,2,0,5] [] [] t28326 = true := by
  dsimp only [t28326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53338_ok,t53339_ok,t53340_ok,t53341_ok,t53342_ok]
  decide +kernel
def t28325 : CertTree := (.branch false t53333 [(2,t53334),(6,t53335),(7,t53336),(9,t53337)])
theorem t28325_ok : checkTreeNode 12 85 9 [1,3,0,8,6,7,0,0,2,0,5] [] [] t28325 = true := by
  dsimp only [t28325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53333_ok,t53334_ok,t53335_ok,t53336_ok,t53337_ok]
  decide +kernel
def t28324 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t28324_ok : checkTreeNode 12 85 9 [1,3,8,0,6,7,0,0,2,0,5] [] [] t28324 = true := by
  decide +kernel
def t28323 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28323_ok : checkTreeNode 12 85 9 [1,3,0,0,6,7,0,0,2,0,5] [8] [] t28323 = true := by
  decide +kernel
def t28322 : CertTree := (.conflictDup 3 5 9 11)
theorem t28322_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,0,2,8,5] [] [] t28322 = true := by
  decide +kernel
def t28321 : CertTree := (.dual 10002 [(227,p 0x172d4916a4174c931439882c518828c2),(1137,p 0x172d4916a41344731431882c418820c2),(454,p 0x1729491e318c)] [])
theorem t28321_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,8,2,0,5] [] [] t28321 = true := by
  decide +kernel
def t28320 : CertTree := (.branch false t53328 [(2,t53329),(5,t53330),(7,t53331),(9,t53332)])
theorem t28320_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,8,0,2,0,5] [] [] t28320 = true := by
  dsimp only [t28320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53328_ok,t53329_ok,t53330_ok,t53331_ok,t53332_ok]
  decide +kernel
def t28319 : CertTree := (.branch false t53323 [(2,t53324),(6,t53325),(7,t53326),(9,t53327)])
theorem t28319_ok : checkTreeNode 12 85 9 [1,3,0,7,6,8,0,0,2,0,5] [] [] t28319 = true := by
  dsimp only [t28319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53323_ok,t53324_ok,t53325_ok,t53326_ok,t53327_ok]
  decide +kernel
def t28318 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28318_ok : checkTreeNode 12 85 9 [1,3,8,7,6,0,0,0,2,0,5] [] [] t28318 = true := by
  decide +kernel
def t28317 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28317_ok : checkTreeNode 12 85 9 [1,3,0,7,6,0,0,0,2,0,5] [8] [] t28317 = true := by
  decide +kernel
def t28316 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t28316_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,8,2,7,5] [] [] t28316 = true := by
  decide +kernel
def t28315 : CertTree := (.advance 8 10 t53322)
theorem t28315_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,8,0,2,7,5] [] [] t28315 = true := by
  dsimp only [t28315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53322_ok]
  decide +kernel
def t28314 : CertTree := (.advance 8 10 t53321)
theorem t28314_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,0,0,2,7,5] [] [] t28314 = true := by
  dsimp only [t28314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53321_ok]
  decide +kernel
def t28313 : CertTree := (.conflictDup 3 5 8 11)
theorem t28313_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,0,0,2,7,5] [] [] t28313 = true := by
  decide +kernel
def t28312 : CertTree := (.conflictDup 0 3 9 11)
theorem t28312_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,0,2,7,5] [] [] t28312 = true := by
  decide +kernel
def t28311 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t28311_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,2,7,5] [8] [] t28311 = true := by
  decide +kernel
def t28310 : CertTree := (.branch false t53316 [(2,t53317),(4,t53318),(5,t53319),(7,t53320)])
theorem t28310_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,0,2,8,5] [] [] t28310 = true := by
  dsimp only [t28310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53316_ok,t53317_ok,t53318_ok,t53319_ok,t53320_ok]
  decide +kernel
def t28309 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28309_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,8,2,0,5] [] [] t28309 = true := by
  decide +kernel
def t28308 : CertTree := (.branch false t53311 [(2,t53312),(4,t53313),(7,t53314),(9,t53315)])
theorem t28308_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,7,0,2,0,5] [] [] t28308 = true := by
  dsimp only [t28308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53311_ok,t53312_ok,t53313_ok,t53314_ok,t53315_ok]
  decide +kernel
def t28307 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t28307_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,7,0,2,0,5] [] [] t28307 = true := by
  decide +kernel
def t28306 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28306_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,7,0,2,0,5] [] [] t28306 = true := by
  decide +kernel
def t28305 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28305_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,7,0,2,0,5] [8] [] t28305 = true := by
  decide +kernel
def t28304 : CertTree := (.branch false t53306 [(2,t53307),(4,t53308),(6,t53309),(7,t53310)])
theorem t28304_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,0,2,8,5] [] [] t28304 = true := by
  dsimp only [t28304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53306_ok,t53307_ok,t53308_ok,t53309_ok,t53310_ok]
  decide +kernel
def t28303 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28303_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,8,2,0,5] [] [] t28303 = true := by
  decide +kernel
def t28302 : CertTree := (.branch false t53301 [(2,t53302),(4,t53303),(7,t53304),(9,t53305)])
theorem t28302_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,8,0,2,0,5] [] [] t28302 = true := by
  dsimp only [t28302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53301_ok,t53302_ok,t53303_ok,t53304_ok,t53305_ok]
  decide +kernel
def t28301 : CertTree := (.branch false t53296 [(2,t53297),(6,t53298),(7,t53299),(9,t53300)])
theorem t28301_ok : checkTreeNode 12 85 9 [1,3,0,6,8,7,0,0,2,0,5] [] [] t28301 = true := by
  dsimp only [t28301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53296_ok,t53297_ok,t53298_ok,t53299_ok,t53300_ok]
  decide +kernel
def t28300 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t28300_ok : checkTreeNode 12 85 9 [1,3,8,6,0,7,0,0,2,0,5] [] [] t28300 = true := by
  decide +kernel
def t28299 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28299_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,0,0,2,0,5] [8] [] t28299 = true := by
  decide +kernel
def t28298 : CertTree := (.conflictDup 3 5 9 11)
theorem t28298_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,0,2,8,5] [] [] t28298 = true := by
  decide +kernel
def t28297 : CertTree := (.dual 10002 [(227,p 0x172d4916a4174c931439882c518828c2),(1137,p 0x172d4916a41344731431882c418820c2),(454,p 0x1729491e318c)] [])
theorem t28297_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,8,2,0,5] [] [] t28297 = true := by
  decide +kernel
def t28296 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t28296_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,8,0,2,0,5] [] [] t28296 = true := by
  decide +kernel
def t28295 : CertTree := (.branch false t53291 [(2,t53292),(6,t53293),(7,t53294),(9,t53295)])
theorem t28295_ok : checkTreeNode 12 85 9 [1,3,0,6,7,8,0,0,2,0,5] [] [] t28295 = true := by
  dsimp only [t28295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53291_ok,t53292_ok,t53293_ok,t53294_ok,t53295_ok]
  decide +kernel
def t28294 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28294_ok : checkTreeNode 12 85 9 [1,3,8,6,7,0,0,0,2,0,5] [] [] t28294 = true := by
  decide +kernel
def t28293 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28293_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,0,0,2,0,5] [8] [] t28293 = true := by
  decide +kernel
def t14295 : CertTree := (.branch false t28335 [(2,t28336),(3,t28337),(5,t28338),(6,t28339),(7,t28340)])
theorem t14295_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,0,2,7,5] [] [] t14295 = true := by
  dsimp only [t14295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28335_ok,t28336_ok,t28337_ok,t28338_ok,t28339_ok,t28340_ok]
  decide +kernel
def t14294 : CertTree := (.dual 100 [(2,p 0x2e5a922d482e992628d2c418820c2),(11,p 0x2e5a922d482688e628d2c418820c2),(3,p 0x2e5a922d482678c628d1c318818c2)] [])
theorem t14294_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,7,2,0,5] [] [] t14294 = true := by
  decide +kernel
def t14293 : CertTree := (.branch false t28329 [(2,t28330),(3,t28331),(5,t28332),(7,t28333),(9,t28334)])
theorem t14293_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,7,0,2,0,5] [] [] t14293 = true := by
  dsimp only [t14293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28329_ok,t28330_ok,t28331_ok,t28332_ok,t28333_ok,t28334_ok]
  decide +kernel
def t14292 : CertTree := (.branch false t28323 [(2,t28324),(3,t28325),(6,t28326),(7,t28327),(9,t28328)])
theorem t14292_ok : checkTreeNode 12 85 8 [1,3,0,0,6,7,0,0,2,0,5] [] [] t14292 = true := by
  dsimp only [t14292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28323_ok,t28324_ok,t28325_ok,t28326_ok,t28327_ok,t28328_ok]
  decide +kernel
def t14291 : CertTree := (.branch false t28317 [(2,t28318),(5,t28319),(6,t28320),(7,t28321),(9,t28322)])
theorem t14291_ok : checkTreeNode 12 85 8 [1,3,0,7,6,0,0,0,2,0,5] [] [] t14291 = true := by
  dsimp only [t14291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28317_ok,t28318_ok,t28319_ok,t28320_ok,t28321_ok,t28322_ok]
  decide +kernel
def t14290 : CertTree := (.dual 10 [(1,p 0x2e5a925d34c731468a41852082902),(1,p 0x2e5a924cf3c63142108)] [])
theorem t14290_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,0,0,2,0,5] [] [] t14290 = true := by
  decide +kernel
def t14289 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t14289_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,0,2,0,5] [7] [] t14289 = true := by
  decide +kernel
def t14288 : CertTree := (.branch false t28311 [(2,t28312),(4,t28313),(5,t28314),(6,t28315),(7,t28316)])
theorem t14288_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,0,2,7,5] [] [] t14288 = true := by
  dsimp only [t14288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28311_ok,t28312_ok,t28313_ok,t28314_ok,t28315_ok,t28316_ok]
  decide +kernel
def t14287 : CertTree := (.dual 9999 [(323,p 0x2e5a922d482e9a2394834518828c2),(322,p 0x2e5a922d482e9a231482c518828c2),(645,p 0x2e5a922d482689a314824418820c2),(968,p 0x294a1a294a)] [])
theorem t14287_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,7,2,0,5] [] [] t14287 = true := by
  decide +kernel
def t14286 : CertTree := (.branch false t28305 [(2,t28306),(4,t28307),(5,t28308),(7,t28309),(9,t28310)])
theorem t14286_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,7,0,2,0,5] [] [] t14286 = true := by
  dsimp only [t14286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28305_ok,t28306_ok,t28307_ok,t28308_ok,t28309_ok,t28310_ok]
  decide +kernel
def t14285 : CertTree := (.branch false t28299 [(2,t28300),(4,t28301),(6,t28302),(7,t28303),(9,t28304)])
theorem t14285_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,0,0,2,0,5] [] [] t14285 = true := by
  dsimp only [t14285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28299_ok,t28300_ok,t28301_ok,t28302_ok,t28303_ok,t28304_ok]
  decide +kernel
def t14284 : CertTree := (.branch false t28293 [(2,t28294),(5,t28295),(6,t28296),(7,t28297),(9,t28298)])
theorem t14284_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,0,0,2,0,5] [] [] t14284 = true := by
  dsimp only [t14284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28293_ok,t28294_ok,t28295_ok,t28296_ok,t28297_ok,t28298_ok]
  decide +kernel
def t14283 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t14283_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,0,0,2,0,5] [] [] t14283 = true := by
  decide +kernel
def t14282 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t14282_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,0,0,2,0,5] [7] [] t14282 = true := by
  decide +kernel
def t6590 : CertTree := (.branch false t14289 [(2,t14290),(3,t14291),(5,t14292),(6,t14293),(7,t14294),(9,t14295)])
theorem t6590_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,0,2,0,5] [] [] t6590 = true := by
  dsimp only [t6590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14289_ok,t14290_ok,t14291_ok,t14292_ok,t14293_ok,t14294_ok,t14295_ok]
  decide +kernel
def t6589 : CertTree := (.branch false t14282 [(2,t14283),(4,t14284),(5,t14285),(6,t14286),(7,t14287),(9,t14288)])
theorem t6589_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,0,2,0,5] [] [] t6589 = true := by
  dsimp only [t6589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14282_ok,t14283_ok,t14284_ok,t14285_ok,t14286_ok,t14287_ok,t14288_ok]
  decide +kernel
def t6588 : CertTree := (.dual 10001 [(625,p 0x5cb524ba699e68a41852082902),(625,p 0x5cb524aa679e58841842082102),(625,p 0x172d492679e6922106),(313,p 0x1529492679a294a),(937,p 0x79a294a)] [])
theorem t6588_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,0,2,0,5] [] [] t6588 = true := by
  decide +kernel
end Pure12L85
