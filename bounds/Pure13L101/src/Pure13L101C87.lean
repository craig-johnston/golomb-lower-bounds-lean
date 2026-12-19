import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23068 : Forces 13 101 9 [1,2,0,5,0,6,0,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23069 : Forces 13 101 9 [1,2,8,5,0,6,0,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23070 : Forces 13 101 9 [1,2,0,5,8,6,0,0,0,0,7,4] [] Required := by
  refine priced 10001 [(455,p 0x32cb2992730839439c834618830c2),(454,p 0x32caa990730839439c834518828c2),(455,p 0x2e9a239ce),(1818,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step51444 : Forces 13 101 10 [1,2,0,5,0,6,8,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51445 : Forces 13 101 10 [1,2,9,5,0,6,8,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51446 : Forces 13 101 10 [1,2,0,5,9,6,8,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step102354 : Forces 13 101 11 [1,2,0,5,0,6,8,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102355 : Forces 13 101 11 [1,2,10,5,0,6,8,9,0,0,7,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102356 : Forces 13 101 11 [1,2,0,5,10,6,8,9,0,0,7,4] [] Required := by
  refine priced 9998 [(833,p 0x32c98940a49c4a4c34618830c2),(834,p 0x2e4a52)] ?_
  decide +kernel

theorem step255813 : Forces 13 101 13 [1,2,0,5,0,6,8,9,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255814 : Forces 13 101 13 [1,2,12,5,0,6,8,9,10,0,7,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step255815 : Forces 13 101 13 [1,2,0,5,12,6,8,9,10,0,7,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step255816 : Forces 13 101 13 [1,2,0,5,0,6,8,9,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168473 : Forces 13 101 12 [1,2,0,5,0,6,8,9,10,0,7,4] [] Required := by
  refine splitGap ?_ step255813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255814⟩, True.intro⟩, step255815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102357 : Forces 13 101 11 [1,2,0,5,0,6,8,9,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168473
  decide +kernel

theorem step102358 : Forces 13 101 11 [1,2,0,5,0,6,8,9,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step51447 : Forces 13 101 10 [1,2,0,5,0,6,8,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step102354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102355⟩, True.intro⟩, step102356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102357⟩, step102358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102359 : Forces 13 101 11 [1,2,0,5,0,6,8,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102360 : Forces 13 101 11 [1,2,10,5,0,6,8,0,9,0,7,4] [] Required := by
  refine priced 5 [(1,p 0xc96a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step102361 : Forces 13 101 11 [1,2,0,5,10,6,8,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071683094144a083c718838c2),(3,p 0x3262924c941c420c24418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step255817 : Forces 13 101 13 [1,2,0,5,0,6,8,10,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255818 : Forces 13 101 13 [1,2,12,5,0,6,8,10,9,0,7,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step255819 : Forces 13 101 13 [1,2,0,5,12,6,8,10,9,0,7,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step255820 : Forces 13 101 13 [1,2,0,5,0,6,8,10,9,12,7,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step168474 : Forces 13 101 12 [1,2,0,5,0,6,8,10,9,0,7,4] [] Required := by
  refine splitGap ?_ step255817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255818⟩, True.intro⟩, step255819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102362 : Forces 13 101 11 [1,2,0,5,0,6,8,10,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168474
  decide +kernel

theorem step102363 : Forces 13 101 11 [1,2,0,5,0,6,8,0,9,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51448 : Forces 13 101 10 [1,2,0,5,0,6,8,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step102359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102360⟩, True.intro⟩, step102361⟩, True.intro⟩, True.intro⟩, step102362⟩, True.intro⟩, step102363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102364 : Forces 13 101 11 [1,2,0,5,0,6,8,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102365 : Forces 13 101 11 [1,2,10,5,0,6,8,0,0,9,7,4] [] Required := by
  refine priced 5 [(1,p 0x16a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step102366 : Forces 13 101 11 [1,2,0,5,10,6,8,0,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step255821 : Forces 13 101 13 [1,2,0,5,0,6,8,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255822 : Forces 13 101 13 [1,2,12,5,0,6,8,10,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255823 : Forces 13 101 13 [1,2,0,5,12,6,8,10,0,9,7,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350212 : Forces 13 101 14 [1,2,0,5,0,6,8,10,12,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350213 : Forces 13 101 14 [1,2,13,5,0,6,8,10,12,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step350214 : Forces 13 101 14 [1,2,0,5,13,6,8,10,12,9,7,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step255824 : Forces 13 101 13 [1,2,0,5,0,6,8,10,12,9,7,4] [] Required := by
  refine splitGap ?_ step350212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350213⟩, True.intro⟩, step350214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168475 : Forces 13 101 12 [1,2,0,5,0,6,8,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step255821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255822⟩, True.intro⟩, step255823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102367 : Forces 13 101 11 [1,2,0,5,0,6,8,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168475
  decide +kernel

theorem step102368 : Forces 13 101 11 [1,2,0,5,0,6,8,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51449 : Forces 13 101 10 [1,2,0,5,0,6,8,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step102364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102365⟩, True.intro⟩, step102366⟩, True.intro⟩, True.intro⟩, step102367⟩, step102368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23071 : Forces 13 101 9 [1,2,0,5,0,6,8,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step51444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51445⟩, True.intro⟩, step51446⟩, True.intro⟩, True.intro⟩, step51447⟩, step51448⟩, step51449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51450 : Forces 13 101 10 [1,2,0,5,0,6,0,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51451 : Forces 13 101 10 [1,2,9,5,0,6,0,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51452 : Forces 13 101 10 [1,2,0,5,9,6,0,8,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step102369 : Forces 13 101 11 [1,2,0,5,0,6,9,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102370 : Forces 13 101 11 [1,2,10,5,0,6,9,8,0,0,7,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102371 : Forces 13 101 11 [1,2,0,5,10,6,9,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step255825 : Forces 13 101 13 [1,2,0,5,0,6,9,8,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255826 : Forces 13 101 13 [1,2,12,5,0,6,9,8,10,0,7,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step255827 : Forces 13 101 13 [1,2,0,5,12,6,9,8,10,0,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255828 : Forces 13 101 13 [1,2,0,5,0,6,9,8,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168476 : Forces 13 101 12 [1,2,0,5,0,6,9,8,10,0,7,4] [] Required := by
  refine splitGap ?_ step255825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255826⟩, True.intro⟩, step255827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102372 : Forces 13 101 11 [1,2,0,5,0,6,9,8,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168476
  decide +kernel

theorem step102373 : Forces 13 101 11 [1,2,0,5,0,6,9,8,0,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step51453 : Forces 13 101 10 [1,2,0,5,0,6,9,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step102369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102370⟩, True.intro⟩, step102371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102372⟩, step102373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102374 : Forces 13 101 11 [1,2,0,5,0,6,0,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102375 : Forces 13 101 11 [1,2,10,5,0,6,0,8,9,0,7,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step102376 : Forces 13 101 11 [1,2,0,5,10,6,0,8,9,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step255829 : Forces 13 101 13 [1,2,0,5,0,6,10,8,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255830 : Forces 13 101 13 [1,2,12,5,0,6,10,8,9,0,7,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step255831 : Forces 13 101 13 [1,2,0,5,12,6,10,8,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255832 : Forces 13 101 13 [1,2,0,5,0,6,10,8,9,12,7,4] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step168477 : Forces 13 101 12 [1,2,0,5,0,6,10,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step255829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255830⟩, True.intro⟩, step255831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102377 : Forces 13 101 11 [1,2,0,5,0,6,10,8,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168477
  decide +kernel

theorem step102378 : Forces 13 101 11 [1,2,0,5,0,6,0,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51454 : Forces 13 101 10 [1,2,0,5,0,6,0,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step102374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102375⟩, True.intro⟩, step102376⟩, True.intro⟩, step102377⟩, True.intro⟩, True.intro⟩, step102378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102379 : Forces 13 101 11 [1,2,0,5,0,6,0,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102380 : Forces 13 101 11 [1,2,10,5,0,6,0,8,0,9,7,4] [] Required := by
  refine priced 10001 [(870,p 0xc96941120e61a3148),(434,p 0xa9294111ce61a2948),(2609,p 0x12948739c314a)] ?_
  decide +kernel

theorem step102381 : Forces 13 101 11 [1,2,0,5,10,6,0,8,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step102382 : Forces 13 101 11 [1,2,0,5,0,6,10,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step255833 : Forces 13 101 13 [1,2,0,5,0,6,0,8,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step255834 : Forces 13 101 13 [1,2,12,5,0,6,0,8,10,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255835 : Forces 13 101 13 [1,2,0,5,12,6,0,8,10,9,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255836 : Forces 13 101 13 [1,2,0,5,0,6,12,8,10,9,7,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step168478 : Forces 13 101 12 [1,2,0,5,0,6,0,8,10,9,7,4] [] Required := by
  refine splitGap ?_ step255833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255834⟩, True.intro⟩, step255835⟩, True.intro⟩, step255836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102383 : Forces 13 101 11 [1,2,0,5,0,6,0,8,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168478
  decide +kernel

theorem step51455 : Forces 13 101 10 [1,2,0,5,0,6,0,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step102379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102380⟩, True.intro⟩, step102381⟩, True.intro⟩, step102382⟩, True.intro⟩, step102383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23072 : Forces 13 101 9 [1,2,0,5,0,6,0,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step51450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51451⟩, True.intro⟩, step51452⟩, True.intro⟩, step51453⟩, True.intro⟩, step51454⟩, step51455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51456 : Forces 13 101 10 [1,2,0,5,0,6,0,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51457 : Forces 13 101 10 [1,2,9,5,0,6,0,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102384 : Forces 13 101 11 [1,2,0,5,9,6,0,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step102385 : Forces 13 101 11 [1,2,10,5,9,6,0,0,8,0,7,4] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step102386 : Forces 13 101 11 [1,2,0,5,9,6,10,0,8,0,7,4] [] Required := by
  refine priced 10001 [(526,p 0xc98a4992907128309414420834618830c2),(527,p 0x32629254941c420c2c418820c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step102387 : Forces 13 101 11 [1,2,0,5,9,6,0,10,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step255837 : Forces 13 101 13 [1,2,0,5,9,6,0,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step255838 : Forces 13 101 13 [1,2,12,5,9,6,0,0,8,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step255839 : Forces 13 101 13 [1,2,0,5,9,6,12,0,8,10,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step255840 : Forces 13 101 13 [1,2,0,5,9,6,0,12,8,10,7,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step168479 : Forces 13 101 12 [1,2,0,5,9,6,0,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step255837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255839⟩, step255840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102388 : Forces 13 101 11 [1,2,0,5,9,6,0,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168479
  decide +kernel

theorem step51458 : Forces 13 101 10 [1,2,0,5,9,6,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102386⟩, step102387⟩, True.intro⟩, step102388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102389 : Forces 13 101 11 [1,2,0,5,0,6,9,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102390 : Forces 13 101 11 [1,2,10,5,0,6,9,0,8,0,7,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step102391 : Forces 13 101 11 [1,2,0,5,10,6,9,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step255841 : Forces 13 101 13 [1,2,0,5,0,6,9,10,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255842 : Forces 13 101 13 [1,2,12,5,0,6,9,10,8,0,7,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step255843 : Forces 13 101 13 [1,2,0,5,12,6,9,10,8,0,7,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255844 : Forces 13 101 13 [1,2,0,5,0,6,9,10,8,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step168480 : Forces 13 101 12 [1,2,0,5,0,6,9,10,8,0,7,4] [] Required := by
  refine splitGap ?_ step255841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255842⟩, True.intro⟩, step255843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102392 : Forces 13 101 11 [1,2,0,5,0,6,9,10,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168480
  decide +kernel

theorem step102393 : Forces 13 101 11 [1,2,0,5,0,6,9,0,8,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51459 : Forces 13 101 10 [1,2,0,5,0,6,9,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102390⟩, True.intro⟩, step102391⟩, True.intro⟩, True.intro⟩, step102392⟩, True.intro⟩, step102393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102394 : Forces 13 101 11 [1,2,0,5,0,6,0,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102395 : Forces 13 101 11 [1,2,10,5,0,6,0,9,8,0,7,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step102396 : Forces 13 101 11 [1,2,0,5,10,6,0,9,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step255845 : Forces 13 101 13 [1,2,0,5,0,6,10,9,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255846 : Forces 13 101 13 [1,2,12,5,0,6,10,9,8,0,7,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step255847 : Forces 13 101 13 [1,2,0,5,12,6,10,9,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255848 : Forces 13 101 13 [1,2,0,5,0,6,10,9,8,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step168481 : Forces 13 101 12 [1,2,0,5,0,6,10,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step255845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255846⟩, True.intro⟩, step255847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102397 : Forces 13 101 11 [1,2,0,5,0,6,10,9,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168481
  decide +kernel

theorem step102398 : Forces 13 101 11 [1,2,0,5,0,6,0,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51460 : Forces 13 101 10 [1,2,0,5,0,6,0,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step102394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102395⟩, True.intro⟩, step102396⟩, True.intro⟩, step102397⟩, True.intro⟩, True.intro⟩, step102398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102399 : Forces 13 101 11 [1,2,0,5,0,6,0,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102400 : Forces 13 101 11 [1,2,10,5,0,6,0,0,8,9,7,4] [] Required := by
  refine collision 1 4 8 10 17 ?_
  decide +kernel

theorem step102401 : Forces 13 101 11 [1,2,0,5,10,6,0,0,8,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step102402 : Forces 13 101 11 [1,2,0,5,0,6,10,0,8,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102403 : Forces 13 101 11 [1,2,0,5,0,6,0,10,8,9,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51461 : Forces 13 101 10 [1,2,0,5,0,6,0,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step102399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102400⟩, True.intro⟩, step102401⟩, True.intro⟩, step102402⟩, step102403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23073 : Forces 13 101 9 [1,2,0,5,0,6,0,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step51456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51457⟩, True.intro⟩, step51458⟩, True.intro⟩, step51459⟩, step51460⟩, True.intro⟩, step51461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51462 : Forces 13 101 10 [1,2,0,5,0,6,0,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51463 : Forces 13 101 10 [1,2,9,5,0,6,0,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51464 : Forces 13 101 10 [1,2,0,5,9,6,0,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step51465 : Forces 13 101 10 [1,2,0,5,0,6,9,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102404 : Forces 13 101 11 [1,2,0,5,0,6,0,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102405 : Forces 13 101 11 [1,2,10,5,0,6,0,9,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102406 : Forces 13 101 11 [1,2,0,5,10,6,0,9,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102407 : Forces 13 101 11 [1,2,0,5,0,6,10,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step102408 : Forces 13 101 11 [1,2,0,5,0,6,0,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51466 : Forces 13 101 10 [1,2,0,5,0,6,0,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step102404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102405⟩, True.intro⟩, step102406⟩, True.intro⟩, step102407⟩, True.intro⟩, step102408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102409 : Forces 13 101 11 [1,2,0,5,0,6,0,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102410 : Forces 13 101 11 [1,2,10,5,0,6,0,0,9,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102411 : Forces 13 101 11 [1,2,0,5,10,6,0,0,9,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102412 : Forces 13 101 11 [1,2,0,5,0,6,10,0,9,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step102413 : Forces 13 101 11 [1,2,0,5,0,6,0,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51467 : Forces 13 101 10 [1,2,0,5,0,6,0,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step102409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102410⟩, True.intro⟩, step102411⟩, True.intro⟩, step102412⟩, step102413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23074 : Forces 13 101 9 [1,2,0,5,0,6,0,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step51462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51463⟩, True.intro⟩, step51464⟩, True.intro⟩, step51465⟩, step51466⟩, step51467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10684 : Forces 13 101 8 [1,2,0,5,0,6,0,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23069⟩, True.intro⟩, step23070⟩, True.intro⟩, step23071⟩, step23072⟩, step23073⟩, step23074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10685 : Forces 13 101 8 [1,2,0,5,0,0,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step10686 : Forces 13 101 8 [1,2,7,5,0,0,6,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step10687 : Forces 13 101 8 [1,2,0,5,7,0,6,0,0,0,0,4] [] Required := by
  refine priced 10002 [(556,p 0xcb2cae520e4c831441882c518828c2),(555,p 0xcb2caa4a0e44731439882c518828c2),(556,p 0x6554c8420318c),(555,p 0x2e5294)] ?_
  decide +kernel

theorem step23075 : Forces 13 101 9 [1,2,0,5,0,7,6,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23076 : Forces 13 101 9 [1,2,8,5,0,7,6,0,0,0,0,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step23077 : Forces 13 101 9 [1,2,0,5,8,7,6,0,0,0,0,4] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step51468 : Forces 13 101 10 [1,2,0,5,0,7,6,8,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step51469 : Forces 13 101 10 [1,2,9,5,0,7,6,8,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step51470 : Forces 13 101 10 [1,2,0,5,9,7,6,8,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step51471 : Forces 13 101 10 [1,2,0,5,0,7,6,8,9,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51472 : Forces 13 101 10 [1,2,0,5,0,7,6,8,0,9,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51473 : Forces 13 101 10 [1,2,0,5,0,7,6,8,0,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23078 : Forces 13 101 9 [1,2,0,5,0,7,6,8,0,0,0,4] [] Required := by
  refine splitGap ?_ step51468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51469⟩, True.intro⟩, step51470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51471⟩, step51472⟩, step51473⟩, True.intro⟩
  decide +kernel

theorem step23079 : Forces 13 101 9 [1,2,0,5,0,7,6,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step51474 : Forces 13 101 10 [1,2,0,5,0,7,6,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51475 : Forces 13 101 10 [1,2,9,5,0,7,6,0,0,8,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step51476 : Forces 13 101 10 [1,2,0,5,9,7,6,0,0,8,0,4] [] Required := by
  refine priced 10004 [(455,p 0x3262d4659290712830841442082c518828c2),(227,p 0xc98b51954941c420c2c518820c2),(227,p 0xc98b51954941c420c24418820c2),(455,p 0xc98b5174c841c420c24418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51477 : Forces 13 101 10 [1,2,0,5,0,7,6,9,0,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step51478 : Forces 13 101 10 [1,2,0,5,0,7,6,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51479 : Forces 13 101 10 [1,2,0,5,0,7,6,0,0,8,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23080 : Forces 13 101 9 [1,2,0,5,0,7,6,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step51474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51475⟩, True.intro⟩, step51476⟩, True.intro⟩, True.intro⟩, step51477⟩, step51478⟩, True.intro⟩, step51479⟩, True.intro⟩
  decide +kernel

theorem step51480 : Forces 13 101 10 [1,2,0,5,0,7,6,0,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51481 : Forces 13 101 10 [1,2,9,5,0,7,6,0,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51482 : Forces 13 101 10 [1,2,0,5,9,7,6,0,0,0,8,4] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step102414 : Forces 13 101 11 [1,2,0,5,0,7,6,9,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102415 : Forces 13 101 11 [1,2,10,5,0,7,6,9,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102416 : Forces 13 101 11 [1,2,0,5,10,7,6,9,0,0,8,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102417 : Forces 13 101 11 [1,2,0,5,0,7,6,9,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step102418 : Forces 13 101 11 [1,2,0,5,0,7,6,9,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51483 : Forces 13 101 10 [1,2,0,5,0,7,6,9,0,0,8,4] [] Required := by
  refine splitGap ?_ step102414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102415⟩, True.intro⟩, step102416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102417⟩, step102418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51484 : Forces 13 101 10 [1,2,0,5,0,7,6,0,9,0,8,4] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step102419 : Forces 13 101 11 [1,2,0,5,0,7,6,0,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102420 : Forces 13 101 11 [1,2,10,5,0,7,6,0,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102421 : Forces 13 101 11 [1,2,0,5,10,7,6,0,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step168482 : Forces 13 101 12 [1,2,0,5,0,7,6,10,0,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168483 : Forces 13 101 12 [1,2,11,5,0,7,6,10,0,9,8,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168484 : Forces 13 101 12 [1,2,0,5,11,7,6,10,0,9,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168485 : Forces 13 101 12 [1,2,0,5,0,7,6,10,11,9,8,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step102422 : Forces 13 101 11 [1,2,0,5,0,7,6,10,0,9,8,4] [] Required := by
  refine splitGap ?_ step168482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168483⟩, True.intro⟩, step168484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102423 : Forces 13 101 11 [1,2,0,5,0,7,6,0,10,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51485 : Forces 13 101 10 [1,2,0,5,0,7,6,0,0,9,8,4] [] Required := by
  refine splitGap ?_ step102419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102420⟩, True.intro⟩, step102421⟩, True.intro⟩, True.intro⟩, step102422⟩, step102423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23081 : Forces 13 101 9 [1,2,0,5,0,7,6,0,0,0,8,4] [] Required := by
  refine splitGap ?_ step51480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51481⟩, True.intro⟩, step51482⟩, True.intro⟩, True.intro⟩, step51483⟩, step51484⟩, step51485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10688 : Forces 13 101 8 [1,2,0,5,0,7,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23076⟩, True.intro⟩, step23077⟩, True.intro⟩, True.intro⟩, step23078⟩, step23079⟩, step23080⟩, step23081⟩, True.intro⟩
  decide +kernel

theorem step23082 : Forces 13 101 9 [1,2,0,5,0,0,6,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step23083 : Forces 13 101 9 [1,2,8,5,0,0,6,7,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step23084 : Forces 13 101 9 [1,2,0,5,8,0,6,7,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step51486 : Forces 13 101 10 [1,2,0,5,0,8,6,7,0,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step51487 : Forces 13 101 10 [1,2,9,5,0,8,6,7,0,0,0,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step51488 : Forces 13 101 10 [1,2,0,5,9,8,6,7,0,0,0,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step51489 : Forces 13 101 10 [1,2,0,5,0,8,6,7,9,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step51490 : Forces 13 101 10 [1,2,0,5,0,8,6,7,0,9,0,4] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a05a4e292622414834618830c2),(694,p 0x19316a2e525025271e314824418820c2),(139,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step51491 : Forces 13 101 10 [1,2,0,5,0,8,6,7,0,0,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23085 : Forces 13 101 9 [1,2,0,5,0,8,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step51486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51487⟩, True.intro⟩, step51488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51489⟩, step51490⟩, step51491⟩, True.intro⟩
  decide +kernel

theorem step23086 : Forces 13 101 9 [1,2,0,5,0,0,6,7,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51492 : Forces 13 101 10 [1,2,0,5,0,0,6,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51493 : Forces 13 101 10 [1,2,9,5,0,0,6,7,0,8,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step51494 : Forces 13 101 10 [1,2,0,5,9,0,6,7,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step51495 : Forces 13 101 10 [1,2,0,5,0,9,6,7,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51496 : Forces 13 101 10 [1,2,0,5,0,0,6,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step51497 : Forces 13 101 10 [1,2,0,5,0,0,6,7,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23087 : Forces 13 101 9 [1,2,0,5,0,0,6,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step51492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51493⟩, True.intro⟩, step51494⟩, step51495⟩, True.intro⟩, True.intro⟩, step51496⟩, True.intro⟩, step51497⟩, True.intro⟩
  decide +kernel

theorem step51498 : Forces 13 101 10 [1,2,0,5,0,0,6,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51499 : Forces 13 101 10 [1,2,9,5,0,0,6,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51500 : Forces 13 101 10 [1,2,0,5,9,0,6,7,0,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102424 : Forces 13 101 11 [1,2,0,5,0,9,6,7,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102425 : Forces 13 101 11 [1,2,10,5,0,9,6,7,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102426 : Forces 13 101 11 [1,2,0,5,10,9,6,7,0,0,8,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102427 : Forces 13 101 11 [1,2,0,5,0,9,6,7,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step102428 : Forces 13 101 11 [1,2,0,5,0,9,6,7,0,10,8,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step51501 : Forces 13 101 10 [1,2,0,5,0,9,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step102424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102425⟩, True.intro⟩, step102426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102427⟩, step102428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51502 : Forces 13 101 10 [1,2,0,5,0,0,6,7,9,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step102429 : Forces 13 101 11 [1,2,0,5,0,0,6,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102430 : Forces 13 101 11 [1,2,10,5,0,0,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102431 : Forces 13 101 11 [1,2,0,5,10,0,6,7,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step168486 : Forces 13 101 12 [1,2,0,5,0,10,6,7,0,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168487 : Forces 13 101 12 [1,2,11,5,0,10,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step168488 : Forces 13 101 12 [1,2,0,5,11,10,6,7,0,9,8,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step168489 : Forces 13 101 12 [1,2,0,5,0,10,6,7,11,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step102432 : Forces 13 101 11 [1,2,0,5,0,10,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step168486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168487⟩, True.intro⟩, step168488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102433 : Forces 13 101 11 [1,2,0,5,0,0,6,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51503 : Forces 13 101 10 [1,2,0,5,0,0,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step102429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102430⟩, True.intro⟩, step102431⟩, step102432⟩, True.intro⟩, True.intro⟩, step102433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23088 : Forces 13 101 9 [1,2,0,5,0,0,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step51498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51499⟩, True.intro⟩, step51500⟩, step51501⟩, True.intro⟩, True.intro⟩, step51502⟩, step51503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10689 : Forces 13 101 8 [1,2,0,5,0,0,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23083⟩, True.intro⟩, step23084⟩, step23085⟩, True.intro⟩, True.intro⟩, step23086⟩, step23087⟩, step23088⟩, True.intro⟩
  decide +kernel

theorem step10690 : Forces 13 101 8 [1,2,0,5,0,0,6,0,7,0,0,4] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

end Pure13L101
