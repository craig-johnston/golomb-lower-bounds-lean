import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23166 : Forces 13 101 9 [1,2,0,5,0,0,0,0,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step23167 : Forces 13 101 9 [1,2,8,5,0,0,0,0,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23168 : Forces 13 101 9 [1,2,0,5,8,0,0,0,0,6,7,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step51708 : Forces 13 101 10 [1,2,0,5,0,8,0,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51709 : Forces 13 101 10 [1,2,9,5,0,8,0,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51710 : Forces 13 101 10 [1,2,0,5,9,8,0,0,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51711 : Forces 13 101 10 [1,2,0,5,0,8,9,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step102764 : Forces 13 101 11 [1,2,0,5,0,8,0,9,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102765 : Forces 13 101 11 [1,2,10,5,0,8,0,9,0,6,7,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step255996 : Forces 13 101 13 [1,2,0,5,10,8,0,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step255997 : Forces 13 101 13 [1,2,12,5,10,8,0,9,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404502 : Forces 13 101 15 [1,2,0,5,10,8,12,9,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404503 : Forces 13 101 15 [1,2,14,5,10,8,12,9,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404504 : Forces 13 101 15 [1,2,0,5,10,8,12,9,14,6,7,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step350239 : Forces 13 101 14 [1,2,0,5,10,8,12,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step404502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255998 : Forces 13 101 13 [1,2,0,5,10,8,12,9,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350239
  decide +kernel

theorem step255999 : Forces 13 101 13 [1,2,0,5,10,8,0,9,12,6,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168602 : Forces 13 101 12 [1,2,0,5,10,8,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step255996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255998⟩, True.intro⟩, step255999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102766 : Forces 13 101 11 [1,2,0,5,10,8,0,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168602
  decide +kernel

theorem step256000 : Forces 13 101 13 [1,2,0,5,0,8,10,9,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256001 : Forces 13 101 13 [1,2,12,5,0,8,10,9,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256002 : Forces 13 101 13 [1,2,0,5,12,8,10,9,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256003 : Forces 13 101 13 [1,2,0,5,0,8,10,9,12,6,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168603 : Forces 13 101 12 [1,2,0,5,0,8,10,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step256000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256001⟩, True.intro⟩, step256002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102767 : Forces 13 101 11 [1,2,0,5,0,8,10,9,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168603
  decide +kernel

theorem step102768 : Forces 13 101 11 [1,2,0,5,0,8,0,9,10,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51712 : Forces 13 101 10 [1,2,0,5,0,8,0,9,0,6,7,4] [] Required := by
  refine splitGap ?_ step102764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102765⟩, True.intro⟩, step102766⟩, True.intro⟩, step102767⟩, True.intro⟩, step102768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51713 : Forces 13 101 10 [1,2,0,5,0,8,0,0,9,6,7,4] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step23169 : Forces 13 101 9 [1,2,0,5,0,8,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step51708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51709⟩, True.intro⟩, step51710⟩, True.intro⟩, step51711⟩, step51712⟩, step51713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51714 : Forces 13 101 10 [1,2,0,5,0,0,8,0,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51715 : Forces 13 101 10 [1,2,9,5,0,0,8,0,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102769 : Forces 13 101 11 [1,2,0,5,9,0,8,0,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102770 : Forces 13 101 11 [1,2,10,5,9,0,8,0,0,6,7,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step256004 : Forces 13 101 13 [1,2,0,5,9,10,8,0,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step256005 : Forces 13 101 13 [1,2,12,5,9,10,8,0,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432438 : Forces 13 101 16 [1,2,0,5,9,10,8,12,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432439 : Forces 13 101 16 [1,2,15,5,9,10,8,12,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432440 : Forces 13 101 16 [1,2,0,5,9,10,8,12,15,6,7,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step404505 : Forces 13 101 15 [1,2,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine splitGap ?_ step432438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350240 : Forces 13 101 14 [1,2,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404505
  decide +kernel

theorem step256006 : Forces 13 101 13 [1,2,0,5,9,10,8,12,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350240
  decide +kernel

theorem step256007 : Forces 13 101 13 [1,2,0,5,9,10,8,0,12,6,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168604 : Forces 13 101 12 [1,2,0,5,9,10,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step256004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256006⟩, step256007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102771 : Forces 13 101 11 [1,2,0,5,9,10,8,0,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168604
  decide +kernel

theorem step256008 : Forces 13 101 13 [1,2,0,5,9,0,8,10,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256009 : Forces 13 101 13 [1,2,12,5,9,0,8,10,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432441 : Forces 13 101 16 [1,2,0,5,9,12,8,10,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432442 : Forces 13 101 16 [1,2,15,5,9,12,8,10,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432443 : Forces 13 101 16 [1,2,0,5,9,12,8,10,15,6,7,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step404506 : Forces 13 101 15 [1,2,0,5,9,12,8,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step432441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350241 : Forces 13 101 14 [1,2,0,5,9,12,8,10,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404506
  decide +kernel

theorem step256010 : Forces 13 101 13 [1,2,0,5,9,12,8,10,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350241
  decide +kernel

theorem step256011 : Forces 13 101 13 [1,2,0,5,9,0,8,10,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168605 : Forces 13 101 12 [1,2,0,5,9,0,8,10,0,6,7,4] [] Required := by
  refine splitGap ?_ step256008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256009⟩, True.intro⟩, True.intro⟩, step256010⟩, True.intro⟩, True.intro⟩, step256011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102772 : Forces 13 101 11 [1,2,0,5,9,0,8,10,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168605
  decide +kernel

theorem step102773 : Forces 13 101 11 [1,2,0,5,9,0,8,0,10,6,7,4] [] Required := by
  refine priced 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step51716 : Forces 13 101 10 [1,2,0,5,9,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step102769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102770⟩, True.intro⟩, True.intro⟩, step102771⟩, True.intro⟩, step102772⟩, step102773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51717 : Forces 13 101 10 [1,2,0,5,0,9,8,0,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step51718 : Forces 13 101 10 [1,2,0,5,0,0,8,9,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step51719 : Forces 13 101 10 [1,2,0,5,0,0,8,0,9,6,7,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23170 : Forces 13 101 9 [1,2,0,5,0,0,8,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step51714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51715⟩, True.intro⟩, step51716⟩, step51717⟩, True.intro⟩, step51718⟩, step51719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51720 : Forces 13 101 10 [1,2,0,5,0,0,0,8,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51721 : Forces 13 101 10 [1,2,9,5,0,0,0,8,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102774 : Forces 13 101 11 [1,2,0,5,9,0,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step102775 : Forces 13 101 11 [1,2,10,5,9,0,0,8,0,6,7,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step256012 : Forces 13 101 13 [1,2,0,5,9,10,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256013 : Forces 13 101 13 [1,2,12,5,9,10,0,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432444 : Forces 13 101 16 [1,2,0,5,9,10,12,8,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432445 : Forces 13 101 16 [1,2,15,5,9,10,12,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432446 : Forces 13 101 16 [1,2,0,5,9,10,12,8,15,6,7,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step404507 : Forces 13 101 15 [1,2,0,5,9,10,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step432444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350242 : Forces 13 101 14 [1,2,0,5,9,10,12,8,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404507
  decide +kernel

theorem step256014 : Forces 13 101 13 [1,2,0,5,9,10,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350242
  decide +kernel

theorem step256015 : Forces 13 101 13 [1,2,0,5,9,10,0,8,12,6,7,4] [] Required := by
  refine priced 9 [(1,p 0xa90730839439c82c518828c2)] ?_
  decide +kernel

theorem step168606 : Forces 13 101 12 [1,2,0,5,9,10,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256014⟩, True.intro⟩, step256015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102776 : Forces 13 101 11 [1,2,0,5,9,10,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168606
  decide +kernel

theorem step256016 : Forces 13 101 13 [1,2,0,5,9,0,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256017 : Forces 13 101 13 [1,2,12,5,9,0,10,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step432447 : Forces 13 101 16 [1,2,0,5,9,12,10,8,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432448 : Forces 13 101 16 [1,2,15,5,9,12,10,8,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432449 : Forces 13 101 16 [1,2,0,5,9,12,10,8,15,6,7,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step404508 : Forces 13 101 15 [1,2,0,5,9,12,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step432447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350243 : Forces 13 101 14 [1,2,0,5,9,12,10,8,0,6,7,4] [] Required := by
  refine advance 3 5 ?_ step404508
  decide +kernel

theorem step256018 : Forces 13 101 13 [1,2,0,5,9,12,10,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350243
  decide +kernel

theorem step256019 : Forces 13 101 13 [1,2,0,5,9,0,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168607 : Forces 13 101 12 [1,2,0,5,9,0,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256017⟩, True.intro⟩, True.intro⟩, step256018⟩, True.intro⟩, True.intro⟩, step256019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102777 : Forces 13 101 11 [1,2,0,5,9,0,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168607
  decide +kernel

theorem step102778 : Forces 13 101 11 [1,2,0,5,9,0,0,8,10,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x133c7314318824418820c2),(1666,p 0x1e318c)] ?_
  decide +kernel

theorem step51722 : Forces 13 101 10 [1,2,0,5,9,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step102774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102775⟩, True.intro⟩, True.intro⟩, step102776⟩, step102777⟩, True.intro⟩, step102778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102779 : Forces 13 101 11 [1,2,0,5,0,9,0,8,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102780 : Forces 13 101 11 [1,2,10,5,0,9,0,8,0,6,7,4] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step256020 : Forces 13 101 13 [1,2,0,5,10,9,0,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256021 : Forces 13 101 13 [1,2,12,5,10,9,0,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404509 : Forces 13 101 15 [1,2,0,5,10,9,12,8,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404510 : Forces 13 101 15 [1,2,14,5,10,9,12,8,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404511 : Forces 13 101 15 [1,2,0,5,10,9,12,8,14,6,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step350244 : Forces 13 101 14 [1,2,0,5,10,9,12,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step404509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256022 : Forces 13 101 13 [1,2,0,5,10,9,12,8,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350244
  decide +kernel

theorem step404512 : Forces 13 101 15 [1,2,0,5,10,9,0,8,12,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404513 : Forces 13 101 15 [1,2,14,5,10,9,0,8,12,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404514 : Forces 13 101 15 [1,2,0,5,10,9,14,8,12,6,7,4] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step350245 : Forces 13 101 14 [1,2,0,5,10,9,0,8,12,6,7,4] [] Required := by
  refine splitGap ?_ step404512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256023 : Forces 13 101 13 [1,2,0,5,10,9,0,8,12,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350245
  decide +kernel

theorem step168608 : Forces 13 101 12 [1,2,0,5,10,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256022⟩, True.intro⟩, step256023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102781 : Forces 13 101 11 [1,2,0,5,10,9,0,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168608
  decide +kernel

theorem step256024 : Forces 13 101 13 [1,2,0,5,0,9,10,8,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256025 : Forces 13 101 13 [1,2,12,5,0,9,10,8,0,6,7,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step256026 : Forces 13 101 13 [1,2,0,5,12,9,10,8,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step256027 : Forces 13 101 13 [1,2,0,5,0,9,10,8,12,6,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168609 : Forces 13 101 12 [1,2,0,5,0,9,10,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step256024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256025⟩, True.intro⟩, step256026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102782 : Forces 13 101 11 [1,2,0,5,0,9,10,8,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step168609
  decide +kernel

theorem step102783 : Forces 13 101 11 [1,2,0,5,0,9,0,8,10,6,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51723 : Forces 13 101 10 [1,2,0,5,0,9,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step102779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102780⟩, True.intro⟩, step102781⟩, True.intro⟩, step102782⟩, True.intro⟩, step102783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51724 : Forces 13 101 10 [1,2,0,5,0,0,9,8,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step51725 : Forces 13 101 10 [1,2,0,5,0,0,0,8,9,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23171 : Forces 13 101 9 [1,2,0,5,0,0,0,8,0,6,7,4] [] Required := by
  refine splitGap ?_ step51720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51721⟩, True.intro⟩, step51722⟩, step51723⟩, step51724⟩, True.intro⟩, step51725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23172 : Forces 13 101 9 [1,2,0,5,0,0,0,0,8,6,7,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10716 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,6,7,4] [] Required := by
  refine splitGap ?_ step23166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23167⟩, True.intro⟩, step23168⟩, step23169⟩, step23170⟩, step23171⟩, step23172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10717 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step10718 : Forces 13 101 8 [1,2,7,5,0,0,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10719 : Forces 13 101 8 [1,2,0,5,7,0,0,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

end Pure13L101
