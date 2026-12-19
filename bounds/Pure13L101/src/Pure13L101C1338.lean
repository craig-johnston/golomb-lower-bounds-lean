import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81039 : Forces 13 101 10 [1,0,0,0,7,0,3,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step219471 : Forces 13 101 12 [1,9,0,0,7,0,3,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step312561 : Forces 13 101 13 [1,9,11,0,7,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383443 : Forces 13 101 14 [1,9,11,12,7,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383444 : Forces 13 101 14 [1,9,11,12,7,13,3,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step383445 : Forces 13 101 14 [1,9,11,12,7,0,3,5,13,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step383446 : Forces 13 101 14 [1,9,11,12,7,0,3,5,0,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step312562 : Forces 13 101 13 [1,9,11,12,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383444⟩, True.intro⟩, True.intro⟩, step383445⟩, step383446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312563 : Forces 13 101 13 [1,9,11,0,7,12,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step312564 : Forces 13 101 13 [1,9,11,0,7,0,3,5,12,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step383447 : Forces 13 101 14 [1,9,11,0,7,0,3,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383448 : Forces 13 101 14 [1,9,11,13,7,0,3,5,0,12,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step383449 : Forces 13 101 14 [1,9,11,0,7,13,3,5,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step383450 : Forces 13 101 14 [1,9,11,0,7,0,3,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step312565 : Forces 13 101 13 [1,9,11,0,7,0,3,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step383447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383448⟩, True.intro⟩, step383449⟩, True.intro⟩, True.intro⟩, step383450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219472 : Forces 13 101 12 [1,9,11,0,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312562⟩, True.intro⟩, step312563⟩, True.intro⟩, True.intro⟩, step312564⟩, step312565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312566 : Forces 13 101 13 [1,9,0,11,7,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383451 : Forces 13 101 14 [1,9,12,11,7,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383452 : Forces 13 101 14 [1,9,12,11,7,13,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383453 : Forces 13 101 14 [1,9,12,11,7,0,3,5,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step421743 : Forces 13 101 15 [1,9,12,11,7,0,3,5,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421744 : Forces 13 101 15 [1,9,12,11,7,14,3,5,0,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step421745 : Forces 13 101 15 [1,9,12,11,7,0,3,5,14,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step383454 : Forces 13 101 14 [1,9,12,11,7,0,3,5,0,13,4,2] [] Required := by
  refine splitGap ?_ step421743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421744⟩, True.intro⟩, True.intro⟩, step421745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312567 : Forces 13 101 13 [1,9,12,11,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383452⟩, True.intro⟩, True.intro⟩, step383453⟩, step383454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312568 : Forces 13 101 13 [1,9,0,11,7,12,3,5,0,0,4,2] [] Required := by
  refine priced 9999 [(476,p 0x65931281893894984a4a3c518828c2),(476,p 0x194c94a04a4e24318818c2),(953,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step312569 : Forces 13 101 13 [1,9,0,11,7,0,3,5,12,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step312570 : Forces 13 101 13 [1,9,0,11,7,0,3,5,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step219473 : Forces 13 101 12 [1,9,0,11,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312567⟩, True.intro⟩, True.intro⟩, step312568⟩, True.intro⟩, True.intro⟩, step312569⟩, step312570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219474 : Forces 13 101 12 [1,9,0,0,7,11,3,5,0,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step219475 : Forces 13 101 12 [1,9,0,0,7,0,3,5,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51ca92629134518828c2),(416,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step312571 : Forces 13 101 13 [1,9,0,0,7,0,3,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383455 : Forces 13 101 14 [1,9,12,0,7,0,3,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421746 : Forces 13 101 15 [1,9,12,13,7,0,3,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421747 : Forces 13 101 15 [1,9,12,13,7,14,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421748 : Forces 13 101 15 [1,9,12,13,7,0,3,5,14,11,4,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step383456 : Forces 13 101 14 [1,9,12,13,7,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step421746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421747⟩, True.intro⟩, True.intro⟩, step421748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383457 : Forces 13 101 14 [1,9,12,0,7,13,3,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383458 : Forces 13 101 14 [1,9,12,0,7,0,3,5,13,11,4,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step312572 : Forces 13 101 13 [1,9,12,0,7,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step383455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383456⟩, True.intro⟩, step383457⟩, True.intro⟩, True.intro⟩, step383458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383459 : Forces 13 101 14 [1,9,0,12,7,0,3,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421749 : Forces 13 101 15 [1,9,13,12,7,0,3,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421750 : Forces 13 101 15 [1,9,13,12,7,14,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421751 : Forces 13 101 15 [1,9,13,12,7,0,3,5,14,11,4,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step383460 : Forces 13 101 14 [1,9,13,12,7,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step421749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421750⟩, True.intro⟩, True.intro⟩, step421751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383461 : Forces 13 101 14 [1,9,0,12,7,13,3,5,0,11,4,2] [] Required := by
  refine priced 14 [(1,p 0x1931281893894984a4a34518828c2)] ?_
  decide +kernel

theorem step383462 : Forces 13 101 14 [1,9,0,12,7,0,3,5,13,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312573 : Forces 13 101 13 [1,9,0,12,7,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step383459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383460⟩, True.intro⟩, True.intro⟩, step383461⟩, True.intro⟩, True.intro⟩, step383462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312574 : Forces 13 101 13 [1,9,0,0,7,12,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312575 : Forces 13 101 13 [1,9,0,0,7,0,3,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step219476 : Forces 13 101 12 [1,9,0,0,7,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step312571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312572⟩, step312573⟩, True.intro⟩, step312574⟩, True.intro⟩, True.intro⟩, step312575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141666 : Forces 13 101 11 [1,9,0,0,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step219471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219472⟩, step219473⟩, True.intro⟩, step219474⟩, True.intro⟩, True.intro⟩, step219475⟩, step219476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81040 : Forces 13 101 10 [1,9,0,0,7,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141666
  decide +kernel

theorem step141667 : Forces 13 101 11 [1,0,9,0,7,0,3,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step312576 : Forces 13 101 13 [1,10,9,0,7,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step312577 : Forces 13 101 13 [1,10,9,12,7,0,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step312578 : Forces 13 101 13 [1,10,9,0,7,12,3,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step312579 : Forces 13 101 13 [1,10,9,0,7,0,3,5,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step383463 : Forces 13 101 14 [1,10,9,0,7,0,3,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383464 : Forces 13 101 14 [1,10,9,13,7,0,3,5,0,12,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step383465 : Forces 13 101 14 [1,10,9,0,7,13,3,5,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step383466 : Forces 13 101 14 [1,10,9,0,7,0,3,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step312580 : Forces 13 101 13 [1,10,9,0,7,0,3,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step383463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383464⟩, True.intro⟩, step383465⟩, True.intro⟩, True.intro⟩, step383466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219477 : Forces 13 101 12 [1,10,9,0,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312577⟩, True.intro⟩, step312578⟩, True.intro⟩, True.intro⟩, step312579⟩, step312580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141668 : Forces 13 101 11 [1,10,9,0,7,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219477
  decide +kernel

theorem step141669 : Forces 13 101 11 [1,0,9,10,7,0,3,5,0,0,4,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step141670 : Forces 13 101 11 [1,0,9,0,7,10,3,5,0,0,4,2] [] Required := by
  refine priced 9996 [(145,p 0x1964c4a0624e31261892932483224082),(72,p 0x1964c4a0624e31261292932483224082),(145,p 0x1964c4a0624e312612929320831a3082),(1377,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step141671 : Forces 13 101 11 [1,0,9,0,7,0,3,5,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step219478 : Forces 13 101 12 [1,0,9,0,7,0,3,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step383467 : Forces 13 101 14 [1,11,9,0,7,0,3,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383468 : Forces 13 101 14 [1,11,9,13,7,0,3,5,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step383469 : Forces 13 101 14 [1,11,9,0,7,13,3,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383470 : Forces 13 101 14 [1,11,9,0,7,0,3,5,13,10,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step312581 : Forces 13 101 13 [1,11,9,0,7,0,3,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step383467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383468⟩, True.intro⟩, step383469⟩, True.intro⟩, True.intro⟩, step383470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219479 : Forces 13 101 12 [1,11,9,0,7,0,3,5,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step312581
  decide +kernel

theorem step219480 : Forces 13 101 12 [1,0,9,11,7,0,3,5,0,10,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219481 : Forces 13 101 12 [1,0,9,0,7,11,3,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219482 : Forces 13 101 12 [1,0,9,0,7,0,3,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step141672 : Forces 13 101 11 [1,0,9,0,7,0,3,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step219478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219479⟩, True.intro⟩, step219480⟩, True.intro⟩, step219481⟩, True.intro⟩, True.intro⟩, step219482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81041 : Forces 13 101 10 [1,0,9,0,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step141667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141668⟩, True.intro⟩, step141669⟩, True.intro⟩, step141670⟩, True.intro⟩, True.intro⟩, step141671⟩, step141672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81042 : Forces 13 101 10 [1,0,0,9,7,0,3,5,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x32c98940c49c99062883107962882),(179,p 0x32a92940949c89062873105922082),(714,p 0xa52838a1082)] ?_
  decide +kernel

theorem step81043 : Forces 13 101 10 [1,0,0,0,7,9,3,5,0,0,4,2] [] Required := by
  refine priced 10006 [(42,p 0x32c98940c49c624c31252e9a24082),(251,p 0x32c98940c49c624c3125269a24082),(42,p 0x32c98940c49c624c31252679a3082),(1297,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step81044 : Forces 13 101 10 [1,0,0,0,7,0,3,5,9,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c5225962882),(417,p 0x1cc61238a1082),(417,p 0x1238a1082),(416,p 0x38a1082)] ?_
  decide +kernel

theorem step81045 : Forces 13 101 10 [1,0,0,0,7,0,3,5,0,9,4,2] [] Required := by
  refine priced 9998 [(357,p 0x19312818939524c5226962882),(357,p 0x19312818939320c51e5962882),(2143,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step38664 : Forces 13 101 9 [1,0,0,0,7,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step81039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81040⟩, step81041⟩, step81042⟩, True.intro⟩, step81043⟩, True.intro⟩, True.intro⟩, step81044⟩, step81045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17382 : Forces 13 101 8 [1,0,0,0,7,0,3,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step38664
  decide +kernel

theorem step17383 : Forces 13 101 8 [1,0,0,0,0,7,3,5,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x659312818938c4989a289a3082),(757,p 0x194c94a069248e1882),(152,p 0x194c94a069238a1082),(454,p 0x5494a459238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17384 : Forces 13 101 8 [1,0,0,0,0,0,3,5,7,0,4,2] [] Required := by
  refine priced 10002 [(133,p 0x64c52462903147329a67962882),(334,p 0x64c524629031472699e5962882),(333,p 0x64c524629031472689e5922082),(467,p 0x2259248e1882),(1200,p 0x59238a1082)] ?_
  decide +kernel

theorem step17385 : Forces 13 101 8 [1,0,0,0,0,0,3,5,0,7,4,2] [] Required := by
  refine priced 10001 [(179,p 0x3262503127329a27962882),(535,p 0x32625031272689e5962882),(774,p 0x2259238a1082),(1369,p 0x59238a1082)] ?_
  decide +kernel

theorem step17386 : Forces 13 101 8 [1,0,0,0,0,0,3,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
