import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38180 : Forces 13 101 9 [1,5,0,0,4,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140675 : Forces 13 101 11 [1,5,8,0,4,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step140676 : Forces 13 101 11 [1,5,8,10,4,0,3,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step140677 : Forces 13 101 11 [1,5,8,0,4,10,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140678 : Forces 13 101 11 [1,5,8,0,4,0,3,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step218350 : Forces 13 101 12 [1,5,8,0,4,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218351 : Forces 13 101 12 [1,5,8,11,4,0,3,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218352 : Forces 13 101 12 [1,5,8,0,4,11,3,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218353 : Forces 13 101 12 [1,5,8,0,4,0,3,11,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step311489 : Forces 13 101 13 [1,5,8,0,4,0,3,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311490 : Forces 13 101 13 [1,5,8,12,4,0,3,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step311491 : Forces 13 101 13 [1,5,8,0,4,12,3,0,10,11,7,2] [] Required := by
  refine priced 5 [(1,p 0x132107162106),(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step447437 : Forces 13 101 17 [1,5,8,0,4,0,3,12,10,11,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447438 : Forces 13 101 17 [1,5,8,16,4,0,3,12,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step447439 : Forces 13 101 17 [1,5,8,0,4,16,3,12,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step439879 : Forces 13 101 16 [1,5,8,0,4,0,3,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step447437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447438⟩, True.intro⟩, step447439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421410 : Forces 13 101 15 [1,5,8,0,4,0,3,12,10,11,7,2] [] Required := by
  refine advance 6 8 ?_ step439879
  decide +kernel

theorem step382760 : Forces 13 101 14 [1,5,8,0,4,0,3,12,10,11,7,2] [] Required := by
  refine advance 0 3 ?_ step421410
  decide +kernel

theorem step311492 : Forces 13 101 13 [1,5,8,0,4,0,3,12,10,11,7,2] [] Required := by
  refine advance 1 3 ?_ step382760
  decide +kernel

theorem step218354 : Forces 13 101 12 [1,5,8,0,4,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step311489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311490⟩, True.intro⟩, step311491⟩, True.intro⟩, step311492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140679 : Forces 13 101 11 [1,5,8,0,4,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step218350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218351⟩, True.intro⟩, step218352⟩, True.intro⟩, step218353⟩, True.intro⟩, step218354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218355 : Forces 13 101 12 [1,5,8,0,4,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step218356 : Forces 13 101 12 [1,5,8,11,4,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step218357 : Forces 13 101 12 [1,5,8,0,4,11,3,0,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218358 : Forces 13 101 12 [1,5,8,0,4,0,3,11,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step311493 : Forces 13 101 13 [1,5,8,0,4,0,3,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311494 : Forces 13 101 13 [1,5,8,12,4,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step311495 : Forces 13 101 13 [1,5,8,0,4,12,3,0,11,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step447440 : Forces 13 101 17 [1,5,8,0,4,0,3,12,11,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447441 : Forces 13 101 17 [1,5,8,16,4,0,3,12,11,10,7,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step447442 : Forces 13 101 17 [1,5,8,0,4,16,3,12,11,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439880 : Forces 13 101 16 [1,5,8,0,4,0,3,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step447440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447441⟩, True.intro⟩, step447442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421411 : Forces 13 101 15 [1,5,8,0,4,0,3,12,11,10,7,2] [] Required := by
  refine advance 6 8 ?_ step439880
  decide +kernel

theorem step382761 : Forces 13 101 14 [1,5,8,0,4,0,3,12,11,10,7,2] [] Required := by
  refine advance 0 3 ?_ step421411
  decide +kernel

theorem step311496 : Forces 13 101 13 [1,5,8,0,4,0,3,12,11,10,7,2] [] Required := by
  refine advance 1 3 ?_ step382761
  decide +kernel

theorem step218359 : Forces 13 101 12 [1,5,8,0,4,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step311493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311494⟩, True.intro⟩, step311495⟩, True.intro⟩, step311496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140680 : Forces 13 101 11 [1,5,8,0,4,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step218355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218356⟩, True.intro⟩, step218357⟩, True.intro⟩, step218358⟩, step218359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80085 : Forces 13 101 10 [1,5,8,0,4,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step140675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140676⟩, True.intro⟩, step140677⟩, True.intro⟩, step140678⟩, step140679⟩, step140680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38181 : Forces 13 101 9 [1,5,8,0,4,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80085
  decide +kernel

theorem step140681 : Forces 13 101 11 [1,5,0,8,4,0,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140682 : Forces 13 101 11 [1,5,10,8,4,0,3,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step140683 : Forces 13 101 11 [1,5,0,8,4,10,3,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a34418820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step218360 : Forces 13 101 12 [1,5,0,8,4,0,3,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218361 : Forces 13 101 12 [1,5,11,8,4,0,3,10,0,0,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step218362 : Forces 13 101 12 [1,5,0,8,4,11,3,10,0,0,7,2] [] Required := by
  refine priced 10002 [(741,p 0x32c94940949c4a4c34618830c2),(370,p 0x324a521c318818c2),(3704,p 0x2a4a52)] ?_
  decide +kernel

theorem step218363 : Forces 13 101 12 [1,5,0,8,4,0,3,10,11,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step421412 : Forces 13 101 15 [1,5,0,8,4,0,3,10,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421413 : Forces 13 101 15 [1,5,14,8,4,0,3,10,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step421414 : Forces 13 101 15 [1,5,0,8,4,14,3,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step439881 : Forces 13 101 16 [1,5,0,8,4,0,3,10,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439882 : Forces 13 101 16 [1,5,15,8,4,0,3,10,14,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step439883 : Forces 13 101 16 [1,5,0,8,4,15,3,10,14,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step421415 : Forces 13 101 15 [1,5,0,8,4,0,3,10,14,11,7,2] [] Required := by
  refine splitGap ?_ step439881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439882⟩, True.intro⟩, True.intro⟩, step439883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382762 : Forces 13 101 14 [1,5,0,8,4,0,3,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step421412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421413⟩, True.intro⟩, True.intro⟩, step421414⟩, True.intro⟩, True.intro⟩, step421415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311497 : Forces 13 101 13 [1,5,0,8,4,0,3,10,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step382762
  decide +kernel

theorem step218364 : Forces 13 101 12 [1,5,0,8,4,0,3,10,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step311497
  decide +kernel

theorem step140684 : Forces 13 101 11 [1,5,0,8,4,0,3,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step218360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218361⟩, True.intro⟩, True.intro⟩, step218362⟩, True.intro⟩, True.intro⟩, step218363⟩, step218364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218365 : Forces 13 101 12 [1,5,0,8,4,0,3,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218366 : Forces 13 101 12 [1,5,11,8,4,0,3,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218367 : Forces 13 101 12 [1,5,0,8,4,11,3,0,10,0,7,2] [] Required := by
  refine priced 5001 [(238,p 0xc98a49931071483094144a083c718838c2),(159,p 0x64c5249928388418420a2c518828c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step218368 : Forces 13 101 12 [1,5,0,8,4,0,3,11,10,0,7,2] [] Required := by
  refine priced 10002 [(182,p 0xc98a48c520628e4c9314418834518828c2),(182,p 0xc98a48c5205a8e4c931441882c518828c2),(727,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step382763 : Forces 13 101 14 [1,5,0,8,4,0,3,0,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382764 : Forces 13 101 14 [1,5,13,8,4,0,3,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step382765 : Forces 13 101 14 [1,5,0,8,4,13,3,0,10,11,7,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step421416 : Forces 13 101 15 [1,5,0,8,4,0,3,13,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421417 : Forces 13 101 15 [1,5,14,8,4,0,3,13,10,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step421418 : Forces 13 101 15 [1,5,0,8,4,14,3,13,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step382766 : Forces 13 101 14 [1,5,0,8,4,0,3,13,10,11,7,2] [] Required := by
  refine splitGap ?_ step421416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421417⟩, True.intro⟩, True.intro⟩, step421418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311498 : Forces 13 101 13 [1,5,0,8,4,0,3,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step382763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382764⟩, True.intro⟩, True.intro⟩, step382765⟩, True.intro⟩, step382766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218369 : Forces 13 101 12 [1,5,0,8,4,0,3,0,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step311498
  decide +kernel

theorem step140685 : Forces 13 101 11 [1,5,0,8,4,0,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step218365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218366⟩, True.intro⟩, True.intro⟩, step218367⟩, True.intro⟩, step218368⟩, True.intro⟩, step218369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218370 : Forces 13 101 12 [1,5,0,8,4,0,3,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218371 : Forces 13 101 12 [1,5,11,8,4,0,3,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step218372 : Forces 13 101 12 [1,5,0,8,4,11,3,0,0,10,7,2] [] Required := by
  refine priced 9998 [(833,p 0x329928388418420a2c518828c2),(2500,p 0x1344841c18c6),(2500,p 0x4a52)] ?_
  decide +kernel

theorem step382767 : Forces 13 101 14 [1,5,0,8,4,0,3,11,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382768 : Forces 13 101 14 [1,5,13,8,4,0,3,11,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382769 : Forces 13 101 14 [1,5,0,8,4,13,3,11,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step439884 : Forces 13 101 16 [1,5,0,8,4,0,3,11,13,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439885 : Forces 13 101 16 [1,5,15,8,4,0,3,11,13,10,7,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step439886 : Forces 13 101 16 [1,5,0,8,4,15,3,11,13,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step421419 : Forces 13 101 15 [1,5,0,8,4,0,3,11,13,10,7,2] [] Required := by
  refine splitGap ?_ step439884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439885⟩, True.intro⟩, True.intro⟩, step439886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382770 : Forces 13 101 14 [1,5,0,8,4,0,3,11,13,10,7,2] [] Required := by
  refine advance 6 8 ?_ step421419
  decide +kernel

theorem step311499 : Forces 13 101 13 [1,5,0,8,4,0,3,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step382767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382768⟩, True.intro⟩, True.intro⟩, step382769⟩, True.intro⟩, True.intro⟩, step382770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218373 : Forces 13 101 12 [1,5,0,8,4,0,3,11,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step311499
  decide +kernel

theorem step382771 : Forces 13 101 14 [1,5,0,8,4,0,3,0,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382772 : Forces 13 101 14 [1,5,13,8,4,0,3,0,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382773 : Forces 13 101 14 [1,5,0,8,4,13,3,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step421420 : Forces 13 101 15 [1,5,0,8,4,0,3,13,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421421 : Forces 13 101 15 [1,5,14,8,4,0,3,13,11,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step421422 : Forces 13 101 15 [1,5,0,8,4,14,3,13,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382774 : Forces 13 101 14 [1,5,0,8,4,0,3,13,11,10,7,2] [] Required := by
  refine splitGap ?_ step421420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421421⟩, True.intro⟩, True.intro⟩, step421422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311500 : Forces 13 101 13 [1,5,0,8,4,0,3,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step382771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382772⟩, True.intro⟩, True.intro⟩, step382773⟩, True.intro⟩, step382774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218374 : Forces 13 101 12 [1,5,0,8,4,0,3,0,11,10,7,2] [] Required := by
  refine advance 3 5 ?_ step311500
  decide +kernel

theorem step140686 : Forces 13 101 11 [1,5,0,8,4,0,3,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step218370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218371⟩, True.intro⟩, True.intro⟩, step218372⟩, True.intro⟩, step218373⟩, step218374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80086 : Forces 13 101 10 [1,5,0,8,4,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step140681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140682⟩, True.intro⟩, True.intro⟩, step140683⟩, True.intro⟩, step140684⟩, step140685⟩, step140686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38182 : Forces 13 101 9 [1,5,0,8,4,0,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80086
  decide +kernel

theorem step140687 : Forces 13 101 11 [1,5,0,0,4,8,3,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step140688 : Forces 13 101 11 [1,5,10,0,4,8,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 7 15 ?_
  decide +kernel

theorem step140689 : Forces 13 101 11 [1,5,0,10,4,8,3,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a34418820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step140690 : Forces 13 101 11 [1,5,0,0,4,8,3,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step382775 : Forces 13 101 14 [1,5,0,0,4,8,3,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step382776 : Forces 13 101 14 [1,5,13,0,4,8,3,0,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x529444841c2908)] ?_
  decide +kernel

theorem step382777 : Forces 13 101 14 [1,5,0,13,4,8,3,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step382778 : Forces 13 101 14 [1,5,0,0,4,8,3,13,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x18a50b1c318818c2),(1,p 0x294a1618c6)] ?_
  decide +kernel

theorem step421423 : Forces 13 101 15 [1,5,0,0,4,8,3,0,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step421424 : Forces 13 101 15 [1,5,14,0,4,8,3,0,10,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step447443 : Forces 13 101 17 [1,5,0,14,4,8,3,0,10,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447444 : Forces 13 101 17 [1,5,16,14,4,8,3,0,10,13,7,2] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step447445 : Forces 13 101 17 [1,5,0,14,4,8,3,16,10,13,7,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step439887 : Forces 13 101 16 [1,5,0,14,4,8,3,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step447443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421425 : Forces 13 101 15 [1,5,0,14,4,8,3,0,10,13,7,2] [] Required := by
  refine advance 4 7 ?_ step439887
  decide +kernel

theorem step421426 : Forces 13 101 15 [1,5,0,0,4,8,3,14,10,13,7,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step382779 : Forces 13 101 14 [1,5,0,0,4,8,3,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step421423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421424⟩, step421425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311501 : Forces 13 101 13 [1,5,0,0,4,8,3,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step382775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382776⟩, step382777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382778⟩, True.intro⟩, step382779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218375 : Forces 13 101 12 [1,5,0,0,4,8,3,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step311501
  decide +kernel

theorem step140691 : Forces 13 101 11 [1,5,0,0,4,8,3,0,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step218375
  decide +kernel

theorem step140692 : Forces 13 101 11 [1,5,0,0,4,8,3,0,0,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x551210710830b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step80087 : Forces 13 101 10 [1,5,0,0,4,8,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step140687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140688⟩, step140689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140690⟩, step140691⟩, step140692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38183 : Forces 13 101 9 [1,5,0,0,4,8,3,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80087
  decide +kernel

theorem step140693 : Forces 13 101 11 [1,5,0,0,4,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311502 : Forces 13 101 13 [1,5,10,0,4,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311503 : Forces 13 101 13 [1,5,10,12,4,0,3,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step311504 : Forces 13 101 13 [1,5,10,0,4,12,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step382780 : Forces 13 101 14 [1,5,10,0,4,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step382781 : Forces 13 101 14 [1,5,10,13,4,0,3,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step382782 : Forces 13 101 14 [1,5,10,0,4,13,3,8,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step382783 : Forces 13 101 14 [1,5,10,0,4,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step311505 : Forces 13 101 13 [1,5,10,0,4,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step382780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382781⟩, True.intro⟩, step382782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382784 : Forces 13 101 14 [1,5,10,0,4,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421427 : Forces 13 101 15 [1,5,10,13,4,0,3,8,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421428 : Forces 13 101 15 [1,5,10,13,4,14,3,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step421429 : Forces 13 101 15 [1,5,10,13,4,0,3,8,14,12,7,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step382785 : Forces 13 101 14 [1,5,10,13,4,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step421427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421428⟩, True.intro⟩, True.intro⟩, step421429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382786 : Forces 13 101 14 [1,5,10,0,4,13,3,8,0,12,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step382787 : Forces 13 101 14 [1,5,10,0,4,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step311506 : Forces 13 101 13 [1,5,10,0,4,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step382784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382785⟩, True.intro⟩, step382786⟩, True.intro⟩, True.intro⟩, step382787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218376 : Forces 13 101 12 [1,5,10,0,4,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step311502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311503⟩, True.intro⟩, step311504⟩, True.intro⟩, True.intro⟩, step311505⟩, step311506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140694 : Forces 13 101 11 [1,5,10,0,4,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218376
  decide +kernel

theorem step311507 : Forces 13 101 13 [1,5,0,10,4,0,3,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311508 : Forces 13 101 13 [1,5,12,10,4,0,3,8,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step311509 : Forces 13 101 13 [1,5,0,10,4,12,3,8,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xcb2625031271493094944a4844718838c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step382788 : Forces 13 101 14 [1,5,0,10,4,0,3,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step382789 : Forces 13 101 14 [1,5,13,10,4,0,3,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step382790 : Forces 13 101 14 [1,5,0,10,4,13,3,8,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step382791 : Forces 13 101 14 [1,5,0,10,4,0,3,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step311510 : Forces 13 101 13 [1,5,0,10,4,0,3,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step382788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382789⟩, True.intro⟩, True.intro⟩, step382790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382792 : Forces 13 101 14 [1,5,0,10,4,0,3,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382793 : Forces 13 101 14 [1,5,13,10,4,0,3,8,0,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step439888 : Forces 13 101 16 [1,5,0,10,4,13,3,8,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439889 : Forces 13 101 16 [1,5,15,10,4,13,3,8,0,12,7,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step439890 : Forces 13 101 16 [1,5,0,10,4,13,3,8,15,12,7,2] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step421430 : Forces 13 101 15 [1,5,0,10,4,13,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step439888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382794 : Forces 13 101 14 [1,5,0,10,4,13,3,8,0,12,7,2] [] Required := by
  refine advance 3 5 ?_ step421430
  decide +kernel

theorem step382795 : Forces 13 101 14 [1,5,0,10,4,0,3,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step311511 : Forces 13 101 13 [1,5,0,10,4,0,3,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step382792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382793⟩, True.intro⟩, True.intro⟩, step382794⟩, True.intro⟩, True.intro⟩, step382795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218377 : Forces 13 101 12 [1,5,0,10,4,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step311507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311508⟩, True.intro⟩, True.intro⟩, step311509⟩, True.intro⟩, True.intro⟩, step311510⟩, step311511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140695 : Forces 13 101 11 [1,5,0,10,4,0,3,8,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218377
  decide +kernel

theorem step140696 : Forces 13 101 11 [1,5,0,0,4,10,3,8,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938d24318818c2)] ?_
  decide +kernel

theorem step311512 : Forces 13 101 13 [1,5,0,0,4,0,3,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step311513 : Forces 13 101 13 [1,5,12,0,4,0,3,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step311514 : Forces 13 101 13 [1,5,0,12,4,0,3,8,10,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step311515 : Forces 13 101 13 [1,5,0,0,4,12,3,8,10,0,7,2] [] Required := by
  refine priced 10004 [(667,p 0x64c5246290314714a3112c518828c2),(1333,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step311516 : Forces 13 101 13 [1,5,0,0,4,0,3,8,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218378 : Forces 13 101 12 [1,5,0,0,4,0,3,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step311512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311513⟩, step311514⟩, True.intro⟩, step311515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140697 : Forces 13 101 11 [1,5,0,0,4,0,3,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step218378
  decide +kernel

theorem step311517 : Forces 13 101 13 [1,5,0,0,4,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step311518 : Forces 13 101 13 [1,5,12,0,4,0,3,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382796 : Forces 13 101 14 [1,5,0,12,4,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382797 : Forces 13 101 14 [1,5,13,12,4,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382798 : Forces 13 101 14 [1,5,0,12,4,13,3,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382799 : Forces 13 101 14 [1,5,0,12,4,0,3,8,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step311519 : Forces 13 101 13 [1,5,0,12,4,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step382796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382797⟩, True.intro⟩, True.intro⟩, step382798⟩, True.intro⟩, True.intro⟩, step382799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311520 : Forces 13 101 13 [1,5,0,0,4,12,3,8,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311521 : Forces 13 101 13 [1,5,0,0,4,0,3,8,12,10,7,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step218379 : Forces 13 101 12 [1,5,0,0,4,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step311517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311518⟩, step311519⟩, True.intro⟩, step311520⟩, True.intro⟩, True.intro⟩, step311521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140698 : Forces 13 101 11 [1,5,0,0,4,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step218379
  decide +kernel

theorem step80088 : Forces 13 101 10 [1,5,0,0,4,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step140693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140694⟩, step140695⟩, True.intro⟩, step140696⟩, True.intro⟩, True.intro⟩, step140697⟩, step140698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38184 : Forces 13 101 9 [1,5,0,0,4,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80088
  decide +kernel

theorem step140699 : Forces 13 101 11 [1,5,0,0,4,0,3,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218380 : Forces 13 101 12 [1,5,10,0,4,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218381 : Forces 13 101 12 [1,5,10,11,4,0,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step218382 : Forces 13 101 12 [1,5,10,0,4,11,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step311522 : Forces 13 101 13 [1,5,10,0,4,0,3,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step311523 : Forces 13 101 13 [1,5,10,12,4,0,3,11,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step311524 : Forces 13 101 13 [1,5,10,0,4,12,3,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step311525 : Forces 13 101 13 [1,5,10,0,4,0,3,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step218383 : Forces 13 101 12 [1,5,10,0,4,0,3,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step311522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311523⟩, True.intro⟩, step311524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311526 : Forces 13 101 13 [1,5,10,0,4,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step311527 : Forces 13 101 13 [1,5,10,12,4,0,3,0,8,11,7,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step311528 : Forces 13 101 13 [1,5,10,0,4,12,3,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step311529 : Forces 13 101 13 [1,5,10,0,4,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step218384 : Forces 13 101 12 [1,5,10,0,4,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step311526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311527⟩, True.intro⟩, step311528⟩, True.intro⟩, step311529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140700 : Forces 13 101 11 [1,5,10,0,4,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step218380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218381⟩, True.intro⟩, step218382⟩, True.intro⟩, step218383⟩, True.intro⟩, step218384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218385 : Forces 13 101 12 [1,5,0,10,4,0,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218386 : Forces 13 101 12 [1,5,11,10,4,0,3,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218387 : Forces 13 101 12 [1,5,0,10,4,11,3,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218388 : Forces 13 101 12 [1,5,0,10,4,0,3,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311530 : Forces 13 101 13 [1,5,0,10,4,0,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311531 : Forces 13 101 13 [1,5,12,10,4,0,3,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step311532 : Forces 13 101 13 [1,5,0,10,4,12,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step311533 : Forces 13 101 13 [1,5,0,10,4,0,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step218389 : Forces 13 101 12 [1,5,0,10,4,0,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step311530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311531⟩, True.intro⟩, True.intro⟩, step311532⟩, True.intro⟩, step311533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140701 : Forces 13 101 11 [1,5,0,10,4,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step218385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218386⟩, True.intro⟩, True.intro⟩, step218387⟩, True.intro⟩, step218388⟩, True.intro⟩, step218389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218390 : Forces 13 101 12 [1,5,0,0,4,10,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step218391 : Forces 13 101 12 [1,5,11,0,4,10,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step311534 : Forces 13 101 13 [1,5,0,11,4,10,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311535 : Forces 13 101 13 [1,5,12,11,4,10,3,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step311536 : Forces 13 101 13 [1,5,0,11,4,10,3,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step447446 : Forces 13 101 17 [1,5,0,11,4,10,3,0,8,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step447447 : Forces 13 101 17 [1,5,16,11,4,10,3,0,8,12,7,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step447448 : Forces 13 101 17 [1,5,0,11,4,10,3,16,8,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step439891 : Forces 13 101 16 [1,5,0,11,4,10,3,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step447446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421431 : Forces 13 101 15 [1,5,0,11,4,10,3,0,8,12,7,2] [] Required := by
  refine advance 3 5 ?_ step439891
  decide +kernel

theorem step382800 : Forces 13 101 14 [1,5,0,11,4,10,3,0,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step421431
  decide +kernel

theorem step311537 : Forces 13 101 13 [1,5,0,11,4,10,3,0,8,12,7,2] [] Required := by
  refine advance 5 7 ?_ step382800
  decide +kernel

theorem step218392 : Forces 13 101 12 [1,5,0,11,4,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step311534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311536⟩, True.intro⟩, step311537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218393 : Forces 13 101 12 [1,5,0,0,4,10,3,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step311538 : Forces 13 101 13 [1,5,0,0,4,10,3,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step311539 : Forces 13 101 13 [1,5,12,0,4,10,3,0,8,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step311540 : Forces 13 101 13 [1,5,0,12,4,10,3,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step311541 : Forces 13 101 13 [1,5,0,0,4,10,3,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step218394 : Forces 13 101 12 [1,5,0,0,4,10,3,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step311538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311539⟩, step311540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140702 : Forces 13 101 11 [1,5,0,0,4,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step218390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218391⟩, step218392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218393⟩, True.intro⟩, step218394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218395 : Forces 13 101 12 [1,5,0,0,4,0,3,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step311542 : Forces 13 101 13 [1,5,11,0,4,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step311543 : Forces 13 101 13 [1,5,11,12,4,0,3,10,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311544 : Forces 13 101 13 [1,5,11,0,4,12,3,10,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step311545 : Forces 13 101 13 [1,5,11,0,4,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218396 : Forces 13 101 12 [1,5,11,0,4,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step311542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311543⟩, True.intro⟩, step311544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311546 : Forces 13 101 13 [1,5,0,11,4,0,3,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step311547 : Forces 13 101 13 [1,5,12,11,4,0,3,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step311548 : Forces 13 101 13 [1,5,0,11,4,12,3,10,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step311549 : Forces 13 101 13 [1,5,0,11,4,0,3,10,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step218397 : Forces 13 101 12 [1,5,0,11,4,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step311546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311547⟩, True.intro⟩, True.intro⟩, step311548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218398 : Forces 13 101 12 [1,5,0,0,4,11,3,10,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step218399 : Forces 13 101 12 [1,5,0,0,4,0,3,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step140703 : Forces 13 101 11 [1,5,0,0,4,0,3,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step218395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218396⟩, step218397⟩, True.intro⟩, step218398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218400 : Forces 13 101 12 [1,5,0,0,4,0,3,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218401 : Forces 13 101 12 [1,5,11,0,4,0,3,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step311550 : Forces 13 101 13 [1,5,0,11,4,0,3,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311551 : Forces 13 101 13 [1,5,12,11,4,0,3,0,8,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311552 : Forces 13 101 13 [1,5,0,11,4,12,3,0,8,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311553 : Forces 13 101 13 [1,5,0,11,4,0,3,12,8,10,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step218402 : Forces 13 101 12 [1,5,0,11,4,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step311550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311551⟩, True.intro⟩, True.intro⟩, step311552⟩, True.intro⟩, step311553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218403 : Forces 13 101 12 [1,5,0,0,4,11,3,0,8,10,7,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step218404 : Forces 13 101 12 [1,5,0,0,4,0,3,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step140704 : Forces 13 101 11 [1,5,0,0,4,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step218400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218401⟩, step218402⟩, True.intro⟩, step218403⟩, True.intro⟩, step218404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80089 : Forces 13 101 10 [1,5,0,0,4,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step140699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140700⟩, step140701⟩, True.intro⟩, step140702⟩, True.intro⟩, step140703⟩, True.intro⟩, step140704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38185 : Forces 13 101 9 [1,5,0,0,4,0,3,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step80089
  decide +kernel

theorem step140705 : Forces 13 101 11 [1,5,0,0,4,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140706 : Forces 13 101 11 [1,5,10,0,4,0,3,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step218405 : Forces 13 101 12 [1,5,0,10,4,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218406 : Forces 13 101 12 [1,5,11,10,4,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218407 : Forces 13 101 12 [1,5,0,10,4,11,3,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218408 : Forces 13 101 12 [1,5,0,10,4,0,3,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step311554 : Forces 13 101 13 [1,5,0,10,4,0,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311555 : Forces 13 101 13 [1,5,12,10,4,0,3,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step311556 : Forces 13 101 13 [1,5,0,10,4,12,3,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311557 : Forces 13 101 13 [1,5,0,10,4,0,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218409 : Forces 13 101 12 [1,5,0,10,4,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step311554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311555⟩, True.intro⟩, True.intro⟩, step311556⟩, True.intro⟩, step311557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140707 : Forces 13 101 11 [1,5,0,10,4,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step218405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218406⟩, True.intro⟩, True.intro⟩, step218407⟩, True.intro⟩, step218408⟩, step218409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140708 : Forces 13 101 11 [1,5,0,0,4,10,3,0,0,8,7,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step218410 : Forces 13 101 12 [1,5,0,0,4,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218411 : Forces 13 101 12 [1,5,11,0,4,0,3,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218412 : Forces 13 101 12 [1,5,0,11,4,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218413 : Forces 13 101 12 [1,5,0,0,4,11,3,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218414 : Forces 13 101 12 [1,5,0,0,4,0,3,10,11,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140709 : Forces 13 101 11 [1,5,0,0,4,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step218410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218411⟩, step218412⟩, True.intro⟩, step218413⟩, True.intro⟩, True.intro⟩, step218414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218415 : Forces 13 101 12 [1,5,0,0,4,0,3,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218416 : Forces 13 101 12 [1,5,11,0,4,0,3,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218417 : Forces 13 101 12 [1,5,0,11,4,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218418 : Forces 13 101 12 [1,5,0,0,4,11,3,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step218419 : Forces 13 101 12 [1,5,0,0,4,0,3,11,10,8,7,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140710 : Forces 13 101 11 [1,5,0,0,4,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step218415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218416⟩, step218417⟩, True.intro⟩, step218418⟩, True.intro⟩, step218419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80090 : Forces 13 101 10 [1,5,0,0,4,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step140705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140706⟩, step140707⟩, True.intro⟩, step140708⟩, True.intro⟩, step140709⟩, step140710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38186 : Forces 13 101 9 [1,5,0,0,4,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step80090
  decide +kernel

theorem step17120 : Forces 13 101 8 [1,5,0,0,4,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step38180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38181⟩, step38182⟩, True.intro⟩, step38183⟩, True.intro⟩, step38184⟩, step38185⟩, step38186⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
