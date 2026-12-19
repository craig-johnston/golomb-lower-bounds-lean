import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27184 : Forces 13 101 9 [1,4,0,0,6,0,2,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58849 : Forces 13 101 10 [1,4,8,0,6,0,2,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step58850 : Forces 13 101 10 [1,4,8,9,6,0,2,0,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step58851 : Forces 13 101 10 [1,4,8,0,6,9,2,0,0,0,7,3] [] Required := by
  refine priced 10002 [(1429,p 0xcae992838841858841842082102),(1428,p 0x55344841c2108),(1429,p 0x5494a42108)] ?_
  decide +kernel

theorem step58852 : Forces 13 101 10 [1,4,8,0,6,0,2,9,0,0,7,3] [] Required := by
  refine priced 2 [(1,p 0xa9294873182108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step178520 : Forces 13 101 12 [1,4,8,0,6,0,2,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178521 : Forces 13 101 12 [1,4,8,11,6,0,2,0,9,0,7,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step178522 : Forces 13 101 12 [1,4,8,0,6,11,2,0,9,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178523 : Forces 13 101 12 [1,4,8,0,6,0,2,11,9,0,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step407496 : Forces 13 101 15 [1,4,8,0,6,0,2,0,9,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407497 : Forces 13 101 15 [1,4,8,14,6,0,2,0,9,11,7,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step407498 : Forces 13 101 15 [1,4,8,0,6,14,2,0,9,11,7,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step433631 : Forces 13 101 16 [1,4,8,0,6,0,2,14,9,11,7,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433632 : Forces 13 101 16 [1,4,8,15,6,0,2,14,9,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step433633 : Forces 13 101 16 [1,4,8,0,6,15,2,14,9,11,7,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step407499 : Forces 13 101 15 [1,4,8,0,6,0,2,14,9,11,7,3] [] Required := by
  refine splitGap ?_ step433631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433632⟩, True.intro⟩, step433633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356259 : Forces 13 101 14 [1,4,8,0,6,0,2,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step407496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407497⟩, True.intro⟩, step407498⟩, True.intro⟩, step407499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266503 : Forces 13 101 13 [1,4,8,0,6,0,2,0,9,11,7,3] [] Required := by
  refine advance 0 3 ?_ step356259
  decide +kernel

theorem step178524 : Forces 13 101 12 [1,4,8,0,6,0,2,0,9,11,7,3] [] Required := by
  refine advance 1 3 ?_ step266503
  decide +kernel

theorem step111255 : Forces 13 101 11 [1,4,8,0,6,0,2,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step178520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178521⟩, True.intro⟩, step178522⟩, True.intro⟩, step178523⟩, True.intro⟩, step178524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58853 : Forces 13 101 10 [1,4,8,0,6,0,2,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111255
  decide +kernel

theorem step178525 : Forces 13 101 12 [1,4,8,0,6,0,2,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step178526 : Forces 13 101 12 [1,4,8,11,6,0,2,0,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178527 : Forces 13 101 12 [1,4,8,0,6,11,2,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178528 : Forces 13 101 12 [1,4,8,0,6,0,2,11,0,9,7,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step407500 : Forces 13 101 15 [1,4,8,0,6,0,2,0,11,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407501 : Forces 13 101 15 [1,4,8,14,6,0,2,0,11,9,7,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step407502 : Forces 13 101 15 [1,4,8,0,6,14,2,0,11,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407503 : Forces 13 101 15 [1,4,8,0,6,0,2,14,11,9,7,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step356260 : Forces 13 101 14 [1,4,8,0,6,0,2,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step407500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407501⟩, True.intro⟩, step407502⟩, True.intro⟩, step407503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266504 : Forces 13 101 13 [1,4,8,0,6,0,2,0,11,9,7,3] [] Required := by
  refine advance 0 3 ?_ step356260
  decide +kernel

theorem step178529 : Forces 13 101 12 [1,4,8,0,6,0,2,0,11,9,7,3] [] Required := by
  refine advance 1 3 ?_ step266504
  decide +kernel

theorem step111256 : Forces 13 101 11 [1,4,8,0,6,0,2,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step178525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178526⟩, True.intro⟩, step178527⟩, True.intro⟩, step178528⟩, step178529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58854 : Forces 13 101 10 [1,4,8,0,6,0,2,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111256
  decide +kernel

theorem step27185 : Forces 13 101 9 [1,4,8,0,6,0,2,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step58849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58850⟩, True.intro⟩, step58851⟩, True.intro⟩, step58852⟩, step58853⟩, step58854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58855 : Forces 13 101 10 [1,4,0,8,6,0,2,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58856 : Forces 13 101 10 [1,4,9,8,6,0,2,0,0,0,7,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step58857 : Forces 13 101 10 [1,4,0,8,6,9,2,0,0,0,7,3] [] Required := by
  refine priced 9997 [(149,p 0x1965931071483094144a083c718838c2),(597,p 0xcb29928388418420a2c418820c2),(597,p 0x6594c941c420c24418820c2),(448,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step58858 : Forces 13 101 10 [1,4,0,8,6,0,2,9,0,0,7,3] [] Required := by
  refine priced 9999 [(476,p 0x1964b4a05a4e4c831441882c518828c2),(159,p 0x1964a4a0524e44831441882c518828c2),(317,p 0x1964a4a0524e44831439882c518828c2),(159,p 0x195ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step178530 : Forces 13 101 12 [1,4,0,8,6,0,2,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178531 : Forces 13 101 12 [1,4,11,8,6,0,2,0,9,0,7,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step178532 : Forces 13 101 12 [1,4,0,8,6,11,2,0,9,0,7,3] [] Required := by
  refine priced 9996 [(370,p 0xc98a49931071483094144a083c718838c2),(741,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step178533 : Forces 13 101 12 [1,4,0,8,6,0,2,11,9,0,7,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step266505 : Forces 13 101 13 [1,4,0,8,6,0,2,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266506 : Forces 13 101 13 [1,4,12,8,6,0,2,0,9,11,7,3] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step266507 : Forces 13 101 13 [1,4,0,8,6,12,2,0,9,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step266508 : Forces 13 101 13 [1,4,0,8,6,0,2,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step178534 : Forces 13 101 12 [1,4,0,8,6,0,2,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step266505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266506⟩, True.intro⟩, True.intro⟩, step266507⟩, True.intro⟩, step266508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111257 : Forces 13 101 11 [1,4,0,8,6,0,2,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step178530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178531⟩, True.intro⟩, True.intro⟩, step178532⟩, True.intro⟩, step178533⟩, True.intro⟩, step178534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58859 : Forces 13 101 10 [1,4,0,8,6,0,2,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111257
  decide +kernel

theorem step178535 : Forces 13 101 12 [1,4,0,8,6,0,2,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178536 : Forces 13 101 12 [1,4,11,8,6,0,2,0,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step178537 : Forces 13 101 12 [1,4,0,8,6,11,2,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step266509 : Forces 13 101 13 [1,4,0,8,6,0,2,11,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266510 : Forces 13 101 13 [1,4,12,8,6,0,2,11,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266511 : Forces 13 101 13 [1,4,0,8,6,12,2,11,0,9,7,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step266512 : Forces 13 101 13 [1,4,0,8,6,0,2,11,12,9,7,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step178538 : Forces 13 101 12 [1,4,0,8,6,0,2,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step266509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266510⟩, True.intro⟩, True.intro⟩, step266511⟩, True.intro⟩, True.intro⟩, step266512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266513 : Forces 13 101 13 [1,4,0,8,6,0,2,0,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266514 : Forces 13 101 13 [1,4,12,8,6,0,2,0,11,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266515 : Forces 13 101 13 [1,4,0,8,6,12,2,0,11,9,7,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step266516 : Forces 13 101 13 [1,4,0,8,6,0,2,12,11,9,7,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step178539 : Forces 13 101 12 [1,4,0,8,6,0,2,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step266513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266514⟩, True.intro⟩, True.intro⟩, step266515⟩, True.intro⟩, step266516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111258 : Forces 13 101 11 [1,4,0,8,6,0,2,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step178535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178536⟩, True.intro⟩, True.intro⟩, step178537⟩, True.intro⟩, step178538⟩, step178539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58860 : Forces 13 101 10 [1,4,0,8,6,0,2,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111258
  decide +kernel

theorem step27186 : Forces 13 101 9 [1,4,0,8,6,0,2,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step58855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58856⟩, True.intro⟩, True.intro⟩, step58857⟩, True.intro⟩, step58858⟩, step58859⟩, step58860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27187 : Forces 13 101 9 [1,4,0,0,6,8,2,0,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27188 : Forces 13 101 9 [1,4,0,0,6,0,2,8,0,0,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step58861 : Forces 13 101 10 [1,4,0,0,6,0,2,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178540 : Forces 13 101 12 [1,4,9,0,6,0,2,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178541 : Forces 13 101 12 [1,4,9,11,6,0,2,0,8,0,7,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step178542 : Forces 13 101 12 [1,4,9,0,6,11,2,0,8,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178543 : Forces 13 101 12 [1,4,9,0,6,0,2,11,8,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step266517 : Forces 13 101 13 [1,4,9,0,6,0,2,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step266518 : Forces 13 101 13 [1,4,9,12,6,0,2,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step266519 : Forces 13 101 13 [1,4,9,0,6,12,2,0,8,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step266520 : Forces 13 101 13 [1,4,9,0,6,0,2,12,8,11,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step178544 : Forces 13 101 12 [1,4,9,0,6,0,2,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step266517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266518⟩, True.intro⟩, step266519⟩, True.intro⟩, step266520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111259 : Forces 13 101 11 [1,4,9,0,6,0,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step178540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178541⟩, True.intro⟩, step178542⟩, True.intro⟩, step178543⟩, True.intro⟩, step178544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58862 : Forces 13 101 10 [1,4,9,0,6,0,2,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111259
  decide +kernel

theorem step178545 : Forces 13 101 12 [1,4,0,9,6,0,2,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178546 : Forces 13 101 12 [1,4,11,9,6,0,2,0,8,0,7,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step266521 : Forces 13 101 13 [1,4,0,9,6,11,2,0,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266522 : Forces 13 101 13 [1,4,12,9,6,11,2,0,8,0,7,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step266523 : Forces 13 101 13 [1,4,0,9,6,11,2,12,8,0,7,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266524 : Forces 13 101 13 [1,4,0,9,6,11,2,0,8,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step178547 : Forces 13 101 12 [1,4,0,9,6,11,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step266521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266523⟩, True.intro⟩, step266524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178548 : Forces 13 101 12 [1,4,0,9,6,0,2,11,8,0,7,3] [] Required := by
  refine priced 99 [(2,p 0xc98a48c520628e4c831441882c518828c2),(3,p 0xc98a48b520528e4c831441882c518828c2),(1,p 0xc98a48a520528e4c831441882c518828c2),(2,p 0xc98a48a520528e4c831439882c518828c2),(3,p 0xc98a48a520528e44731439882c518828c2)] ?_
  decide +kernel

theorem step266525 : Forces 13 101 13 [1,4,0,9,6,0,2,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266526 : Forces 13 101 13 [1,4,12,9,6,0,2,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step266527 : Forces 13 101 13 [1,4,0,9,6,12,2,0,8,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step266528 : Forces 13 101 13 [1,4,0,9,6,0,2,12,8,11,7,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step178549 : Forces 13 101 12 [1,4,0,9,6,0,2,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step266525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266526⟩, True.intro⟩, True.intro⟩, step266527⟩, True.intro⟩, step266528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111260 : Forces 13 101 11 [1,4,0,9,6,0,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step178545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178546⟩, True.intro⟩, True.intro⟩, step178547⟩, True.intro⟩, step178548⟩, True.intro⟩, step178549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58863 : Forces 13 101 10 [1,4,0,9,6,0,2,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111260
  decide +kernel

theorem step266529 : Forces 13 101 13 [1,4,0,0,6,9,2,0,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step266530 : Forces 13 101 13 [1,4,12,0,6,9,2,0,8,0,7,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step356261 : Forces 13 101 14 [1,4,0,12,6,9,2,0,8,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356262 : Forces 13 101 14 [1,4,13,12,6,9,2,0,8,0,7,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step356263 : Forces 13 101 14 [1,4,0,12,6,9,2,13,8,0,7,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step407504 : Forces 13 101 15 [1,4,0,12,6,9,2,0,8,13,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407505 : Forces 13 101 15 [1,4,14,12,6,9,2,0,8,13,7,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step407506 : Forces 13 101 15 [1,4,0,12,6,9,2,14,8,13,7,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step356264 : Forces 13 101 14 [1,4,0,12,6,9,2,0,8,13,7,3] [] Required := by
  refine splitGap ?_ step407504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266531 : Forces 13 101 13 [1,4,0,12,6,9,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step356261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356263⟩, True.intro⟩, step356264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266532 : Forces 13 101 13 [1,4,0,0,6,9,2,12,8,0,7,3] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step356265 : Forces 13 101 14 [1,4,0,0,6,9,2,0,8,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step356266 : Forces 13 101 14 [1,4,13,0,6,9,2,0,8,12,7,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step356267 : Forces 13 101 14 [1,4,0,13,6,9,2,0,8,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step356268 : Forces 13 101 14 [1,4,0,0,6,9,2,13,8,12,7,3] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step266533 : Forces 13 101 13 [1,4,0,0,6,9,2,0,8,12,7,3] [] Required := by
  refine splitGap ?_ step356265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356266⟩, step356267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178550 : Forces 13 101 12 [1,4,0,0,6,9,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step266529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266530⟩, step266531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266532⟩, True.intro⟩, step266533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111261 : Forces 13 101 11 [1,4,0,0,6,9,2,0,8,0,7,3] [] Required := by
  refine advance 5 7 ?_ step178550
  decide +kernel

theorem step58864 : Forces 13 101 10 [1,4,0,0,6,9,2,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step111261
  decide +kernel

theorem step58865 : Forces 13 101 10 [1,4,0,0,6,0,2,9,8,0,7,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314914a40a51c992628f2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step178551 : Forces 13 101 12 [1,4,0,0,6,0,2,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178552 : Forces 13 101 12 [1,4,11,0,6,0,2,0,8,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178553 : Forces 13 101 12 [1,4,0,11,6,0,2,0,8,9,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step178554 : Forces 13 101 12 [1,4,0,0,6,11,2,0,8,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step178555 : Forces 13 101 12 [1,4,0,0,6,0,2,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111262 : Forces 13 101 11 [1,4,0,0,6,0,2,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step178551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178552⟩, step178553⟩, True.intro⟩, step178554⟩, True.intro⟩, step178555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58866 : Forces 13 101 10 [1,4,0,0,6,0,2,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step111262
  decide +kernel

theorem step27189 : Forces 13 101 9 [1,4,0,0,6,0,2,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step58861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58862⟩, step58863⟩, True.intro⟩, step58864⟩, True.intro⟩, step58865⟩, True.intro⟩, step58866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58867 : Forces 13 101 10 [1,4,0,0,6,0,2,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178556 : Forces 13 101 12 [1,4,9,0,6,0,2,0,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step178557 : Forces 13 101 12 [1,4,9,11,6,0,2,0,0,8,7,3] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step178558 : Forces 13 101 12 [1,4,9,0,6,11,2,0,0,8,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178559 : Forces 13 101 12 [1,4,9,0,6,0,2,11,0,8,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step178560 : Forces 13 101 12 [1,4,9,0,6,0,2,0,11,8,7,3] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x89083873182108)] ?_
  decide +kernel

theorem step111263 : Forces 13 101 11 [1,4,9,0,6,0,2,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step178556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178557⟩, True.intro⟩, step178558⟩, True.intro⟩, step178559⟩, step178560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58868 : Forces 13 101 10 [1,4,9,0,6,0,2,0,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step111263
  decide +kernel

theorem step58869 : Forces 13 101 10 [1,4,0,9,6,0,2,0,0,8,7,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step58870 : Forces 13 101 10 [1,4,0,0,6,9,2,0,0,8,7,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step266534 : Forces 13 101 13 [1,4,0,0,6,0,2,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step356269 : Forces 13 101 14 [1,4,12,0,6,0,2,9,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407507 : Forces 13 101 15 [1,4,12,13,6,0,2,9,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407508 : Forces 13 101 15 [1,4,12,13,6,14,2,9,0,8,7,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407509 : Forces 13 101 15 [1,4,12,13,6,0,2,9,14,8,7,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step356270 : Forces 13 101 14 [1,4,12,13,6,0,2,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step407507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407508⟩, True.intro⟩, True.intro⟩, step407509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356271 : Forces 13 101 14 [1,4,12,0,6,13,2,9,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356272 : Forces 13 101 14 [1,4,12,0,6,0,2,9,13,8,7,3] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step266535 : Forces 13 101 13 [1,4,12,0,6,0,2,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step356269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356270⟩, True.intro⟩, step356271⟩, True.intro⟩, True.intro⟩, step356272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266536 : Forces 13 101 13 [1,4,0,12,6,0,2,9,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step266537 : Forces 13 101 13 [1,4,0,0,6,12,2,9,0,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step266538 : Forces 13 101 13 [1,4,0,0,6,0,2,9,12,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178561 : Forces 13 101 12 [1,4,0,0,6,0,2,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step266534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266535⟩, step266536⟩, True.intro⟩, step266537⟩, True.intro⟩, True.intro⟩, step266538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111264 : Forces 13 101 11 [1,4,0,0,6,0,2,9,0,8,7,3] [] Required := by
  refine advance 6 8 ?_ step178561
  decide +kernel

theorem step58871 : Forces 13 101 10 [1,4,0,0,6,0,2,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step111264
  decide +kernel

theorem step178562 : Forces 13 101 12 [1,4,0,0,6,0,2,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178563 : Forces 13 101 12 [1,4,11,0,6,0,2,0,9,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178564 : Forces 13 101 12 [1,4,0,11,6,0,2,0,9,8,7,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step178565 : Forces 13 101 12 [1,4,0,0,6,11,2,0,9,8,7,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step178566 : Forces 13 101 12 [1,4,0,0,6,0,2,11,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111265 : Forces 13 101 11 [1,4,0,0,6,0,2,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step178562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178563⟩, step178564⟩, True.intro⟩, step178565⟩, True.intro⟩, step178566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58872 : Forces 13 101 10 [1,4,0,0,6,0,2,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step111265
  decide +kernel

theorem step27190 : Forces 13 101 9 [1,4,0,0,6,0,2,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step58867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58868⟩, step58869⟩, True.intro⟩, step58870⟩, True.intro⟩, step58871⟩, step58872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12414 : Forces 13 101 8 [1,4,0,0,6,0,2,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step27184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27185⟩, step27186⟩, True.intro⟩, step27187⟩, True.intro⟩, step27188⟩, step27189⟩, step27190⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
