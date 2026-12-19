import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34858 : Forces 13 101 9 [1,4,0,3,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step34859 : Forces 13 101 9 [1,4,8,3,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step34860 : Forces 13 101 9 [1,4,0,3,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step74408 : Forces 13 101 10 [1,4,0,3,0,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74409 : Forces 13 101 10 [1,4,9,3,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74410 : Forces 13 101 10 [1,4,0,3,9,8,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134150 : Forces 13 101 11 [1,4,0,3,0,8,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134151 : Forces 13 101 11 [1,4,10,3,0,8,9,7,0,6,0,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step134152 : Forces 13 101 11 [1,4,0,3,10,8,9,7,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134153 : Forces 13 101 11 [1,4,0,3,0,8,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step134154 : Forces 13 101 11 [1,4,0,3,0,8,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step74411 : Forces 13 101 10 [1,4,0,3,0,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step134150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134151⟩, True.intro⟩, step134152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134153⟩, True.intro⟩, step134154⟩, True.intro⟩
  decide +kernel

theorem step74412 : Forces 13 101 10 [1,4,0,3,0,8,0,7,9,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134155 : Forces 13 101 11 [1,4,0,3,0,8,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134156 : Forces 13 101 11 [1,4,10,3,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step302561 : Forces 13 101 13 [1,4,0,3,10,8,0,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302562 : Forces 13 101 13 [1,4,12,3,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step417992 : Forces 13 101 15 [1,4,0,3,10,8,12,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417993 : Forces 13 101 15 [1,4,14,3,10,8,12,7,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417994 : Forces 13 101 15 [1,4,0,3,10,8,12,7,14,6,9,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step376666 : Forces 13 101 14 [1,4,0,3,10,8,12,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step417992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302563 : Forces 13 101 13 [1,4,0,3,10,8,12,7,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step376666
  decide +kernel

theorem step302564 : Forces 13 101 13 [1,4,0,3,10,8,0,7,12,6,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step210190 : Forces 13 101 12 [1,4,0,3,10,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step302561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302563⟩, True.intro⟩, step302564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134157 : Forces 13 101 11 [1,4,0,3,10,8,0,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step210190
  decide +kernel

theorem step134158 : Forces 13 101 11 [1,4,0,3,0,8,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step134159 : Forces 13 101 11 [1,4,0,3,0,8,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step74413 : Forces 13 101 10 [1,4,0,3,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step134155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134156⟩, True.intro⟩, step134157⟩, True.intro⟩, step134158⟩, True.intro⟩, step134159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34861 : Forces 13 101 9 [1,4,0,3,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step74408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74409⟩, True.intro⟩, step74410⟩, True.intro⟩, step74411⟩, True.intro⟩, step74412⟩, True.intro⟩, step74413⟩, True.intro⟩
  decide +kernel

theorem step74414 : Forces 13 101 10 [1,4,0,3,0,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74415 : Forces 13 101 10 [1,4,9,3,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e54f1ca40c51852882942),(2,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step74416 : Forces 13 101 10 [1,4,0,3,9,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134160 : Forces 13 101 11 [1,4,0,3,0,9,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134161 : Forces 13 101 11 [1,4,10,3,0,9,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step134162 : Forces 13 101 11 [1,4,0,3,10,9,8,7,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134163 : Forces 13 101 11 [1,4,0,3,0,9,8,7,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step210191 : Forces 13 101 12 [1,4,0,3,0,9,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step210192 : Forces 13 101 12 [1,4,11,3,0,9,8,7,0,6,10,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step376667 : Forces 13 101 14 [1,4,0,3,11,9,8,7,0,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376668 : Forces 13 101 14 [1,4,13,3,11,9,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376669 : Forces 13 101 14 [1,4,0,3,11,9,8,7,13,6,10,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step302565 : Forces 13 101 13 [1,4,0,3,11,9,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step376667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210193 : Forces 13 101 12 [1,4,0,3,11,9,8,7,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step302565
  decide +kernel

theorem step210194 : Forces 13 101 12 [1,4,0,3,0,9,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step134164 : Forces 13 101 11 [1,4,0,3,0,9,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step210191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210192⟩, True.intro⟩, step210193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74417 : Forces 13 101 10 [1,4,0,3,0,9,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step134160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134161⟩, True.intro⟩, step134162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134163⟩, True.intro⟩, step134164⟩, True.intro⟩
  decide +kernel

theorem step74418 : Forces 13 101 10 [1,4,0,3,0,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74419 : Forces 13 101 10 [1,4,0,3,0,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step34862 : Forces 13 101 9 [1,4,0,3,0,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step74414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74415⟩, True.intro⟩, step74416⟩, step74417⟩, True.intro⟩, True.intro⟩, step74418⟩, True.intro⟩, step74419⟩, True.intro⟩
  decide +kernel

theorem step34863 : Forces 13 101 9 [1,4,0,3,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step74420 : Forces 13 101 10 [1,4,0,3,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step74421 : Forces 13 101 10 [1,4,9,3,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step210195 : Forces 13 101 12 [1,4,0,3,9,0,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step210196 : Forces 13 101 12 [1,4,11,3,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step376670 : Forces 13 101 14 [1,4,0,3,9,11,0,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step376671 : Forces 13 101 14 [1,4,13,3,9,11,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376672 : Forces 13 101 14 [1,4,0,3,9,11,13,7,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step376673 : Forces 13 101 14 [1,4,0,3,9,11,0,7,13,6,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step302566 : Forces 13 101 13 [1,4,0,3,9,11,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step376670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376672⟩, True.intro⟩, step376673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210197 : Forces 13 101 12 [1,4,0,3,9,11,0,7,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step302566
  decide +kernel

theorem step376674 : Forces 13 101 14 [1,4,0,3,9,0,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376675 : Forces 13 101 14 [1,4,13,3,9,0,11,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step438450 : Forces 13 101 16 [1,4,0,3,9,13,11,7,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438451 : Forces 13 101 16 [1,4,15,3,9,13,11,7,0,6,8,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438452 : Forces 13 101 16 [1,4,0,3,9,13,11,7,15,6,8,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step417995 : Forces 13 101 15 [1,4,0,3,9,13,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step438450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376676 : Forces 13 101 14 [1,4,0,3,9,13,11,7,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step417995
  decide +kernel

theorem step376677 : Forces 13 101 14 [1,4,0,3,9,0,11,7,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step302567 : Forces 13 101 13 [1,4,0,3,9,0,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step376674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376675⟩, True.intro⟩, True.intro⟩, step376676⟩, True.intro⟩, True.intro⟩, step376677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210198 : Forces 13 101 12 [1,4,0,3,9,0,11,7,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step302567
  decide +kernel

theorem step210199 : Forces 13 101 12 [1,4,0,3,9,0,0,7,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step134165 : Forces 13 101 11 [1,4,0,3,9,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step210195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210196⟩, True.intro⟩, True.intro⟩, step210197⟩, step210198⟩, True.intro⟩, step210199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74422 : Forces 13 101 10 [1,4,0,3,9,0,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134165
  decide +kernel

theorem step210200 : Forces 13 101 12 [1,4,0,3,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210201 : Forces 13 101 12 [1,4,11,3,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step210202 : Forces 13 101 12 [1,4,0,3,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step302568 : Forces 13 101 13 [1,4,0,3,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302569 : Forces 13 101 13 [1,4,12,3,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step376678 : Forces 13 101 14 [1,4,0,3,12,9,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376679 : Forces 13 101 14 [1,4,13,3,12,9,11,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376680 : Forces 13 101 14 [1,4,0,3,12,9,11,7,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step302570 : Forces 13 101 13 [1,4,0,3,12,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step376678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302571 : Forces 13 101 13 [1,4,0,3,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210203 : Forces 13 101 12 [1,4,0,3,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step302568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302569⟩, True.intro⟩, step302570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210204 : Forces 13 101 12 [1,4,0,3,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step134166 : Forces 13 101 11 [1,4,0,3,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step210200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210201⟩, True.intro⟩, step210202⟩, True.intro⟩, step210203⟩, True.intro⟩, step210204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74423 : Forces 13 101 10 [1,4,0,3,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134166
  decide +kernel

theorem step74424 : Forces 13 101 10 [1,4,0,3,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step74425 : Forces 13 101 10 [1,4,0,3,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step34864 : Forces 13 101 9 [1,4,0,3,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step74420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74421⟩, True.intro⟩, step74422⟩, step74423⟩, step74424⟩, True.intro⟩, step74425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15505 : Forces 13 101 8 [1,4,0,3,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step34858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34859⟩, True.intro⟩, step34860⟩, step34861⟩, step34862⟩, True.intro⟩, step34863⟩, True.intro⟩, step34864⟩, True.intro⟩
  decide +kernel

theorem step34865 : Forces 13 101 9 [1,4,0,3,0,0,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step34866 : Forces 13 101 9 [1,4,8,3,0,0,0,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step34867 : Forces 13 101 9 [1,4,0,3,8,0,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(119,p 0x64c5a862d2655549314418834618830c2),(833,p 0x64c5a862d265544731439882c518828c2),(119,p 0x64c5a862d255544731439882c518828c2),(834,p 0x316b1e318c)] ?_
  decide +kernel

theorem step74426 : Forces 13 101 10 [1,4,0,3,0,8,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74427 : Forces 13 101 10 [1,4,9,3,0,8,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step74428 : Forces 13 101 10 [1,4,0,3,9,8,0,0,7,6,0,2] [] Required := by
  refine priced 9997 [(588,p 0x3262d4316932a92730739439c834518828c2),(588,p 0x3262d431692a990730739439c82c418820c2),(589,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74429 : Forces 13 101 10 [1,4,0,3,0,8,9,0,7,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74430 : Forces 13 101 10 [1,4,0,3,0,8,0,9,7,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134167 : Forces 13 101 11 [1,4,0,3,0,8,0,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134168 : Forces 13 101 11 [1,4,10,3,0,8,0,0,7,6,9,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step134169 : Forces 13 101 11 [1,4,0,3,10,8,0,0,7,6,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step134170 : Forces 13 101 11 [1,4,0,3,0,8,10,0,7,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134171 : Forces 13 101 11 [1,4,0,3,0,8,0,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step74431 : Forces 13 101 10 [1,4,0,3,0,8,0,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step134167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134168⟩, True.intro⟩, step134169⟩, True.intro⟩, step134170⟩, step134171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34868 : Forces 13 101 9 [1,4,0,3,0,8,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step74426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74427⟩, True.intro⟩, step74428⟩, True.intro⟩, step74429⟩, step74430⟩, True.intro⟩, True.intro⟩, step74431⟩, True.intro⟩
  decide +kernel

theorem step34869 : Forces 13 101 9 [1,4,0,3,0,0,8,0,7,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step34870 : Forces 13 101 9 [1,4,0,3,0,0,0,8,7,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step34871 : Forces 13 101 9 [1,4,0,3,0,0,0,0,7,6,8,2] [] Required := by
  refine priced 10003 [(233,p 0xcaa99e39482c418820c2),(1395,p 0xaa679e314824418820c2),(698,p 0x89e6962948),(232,p 0x1e318c)] ?_
  decide +kernel

theorem step15506 : Forces 13 101 8 [1,4,0,3,0,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step34865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34866⟩, True.intro⟩, step34867⟩, step34868⟩, step34869⟩, step34870⟩, True.intro⟩, True.intro⟩, step34871⟩, True.intro⟩
  decide +kernel

theorem step34872 : Forces 13 101 9 [1,4,0,3,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step34873 : Forces 13 101 9 [1,4,8,3,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 4 9 12 15 ?_
  decide +kernel

theorem step34874 : Forces 13 101 9 [1,4,0,3,8,0,0,0,0,6,7,2] [] Required := by
  refine priced 10000 [(556,p 0x1965344731439882c518828c2),(555,p 0x1955344731439882c518828c2),(1111,p 0x2689e318c),(1111,p 0x89e318c)] ?_
  decide +kernel

theorem step134172 : Forces 13 101 11 [1,4,0,3,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134173 : Forces 13 101 11 [1,4,10,3,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134174 : Forces 13 101 11 [1,4,0,3,10,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210205 : Forces 13 101 12 [1,4,0,3,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210206 : Forces 13 101 12 [1,4,11,3,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302572 : Forces 13 101 13 [1,4,0,3,11,8,10,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step302573 : Forces 13 101 13 [1,4,12,3,11,8,10,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302574 : Forces 13 101 13 [1,4,0,3,11,8,10,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step302575 : Forces 13 101 13 [1,4,0,3,11,8,10,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step210207 : Forces 13 101 12 [1,4,0,3,11,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step302572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302574⟩, step302575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302576 : Forces 13 101 13 [1,4,0,3,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302577 : Forces 13 101 13 [1,4,12,3,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302578 : Forces 13 101 13 [1,4,0,3,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302579 : Forces 13 101 13 [1,4,0,3,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step210208 : Forces 13 101 12 [1,4,0,3,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step302576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302577⟩, True.intro⟩, step302578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302580 : Forces 13 101 13 [1,4,0,3,0,8,10,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302581 : Forces 13 101 13 [1,4,12,3,0,8,10,0,11,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302582 : Forces 13 101 13 [1,4,0,3,12,8,10,0,11,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step417996 : Forces 13 101 15 [1,4,0,3,0,8,10,12,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417997 : Forces 13 101 15 [1,4,14,3,0,8,10,12,11,6,7,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step417998 : Forces 13 101 15 [1,4,0,3,14,8,10,12,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step376681 : Forces 13 101 14 [1,4,0,3,0,8,10,12,11,6,7,2] [] Required := by
  refine splitGap ?_ step417996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417997⟩, True.intro⟩, step417998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302583 : Forces 13 101 13 [1,4,0,3,0,8,10,12,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376681
  decide +kernel

theorem step210209 : Forces 13 101 12 [1,4,0,3,0,8,10,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step302580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302581⟩, True.intro⟩, step302582⟩, True.intro⟩, True.intro⟩, step302583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134175 : Forces 13 101 11 [1,4,0,3,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step210205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210206⟩, True.intro⟩, step210207⟩, True.intro⟩, True.intro⟩, step210208⟩, step210209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210210 : Forces 13 101 12 [1,4,0,3,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210211 : Forces 13 101 12 [1,4,11,3,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302584 : Forces 13 101 13 [1,4,0,3,11,8,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302585 : Forces 13 101 13 [1,4,12,3,11,8,0,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302586 : Forces 13 101 13 [1,4,0,3,11,8,12,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step302587 : Forces 13 101 13 [1,4,0,3,11,8,0,10,12,6,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step210212 : Forces 13 101 12 [1,4,0,3,11,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step302584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302586⟩, True.intro⟩, step302587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302588 : Forces 13 101 13 [1,4,0,3,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302589 : Forces 13 101 13 [1,4,12,3,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302590 : Forces 13 101 13 [1,4,0,3,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step417999 : Forces 13 101 15 [1,4,0,3,0,8,11,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418000 : Forces 13 101 15 [1,4,14,3,0,8,11,10,12,6,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418001 : Forces 13 101 15 [1,4,0,3,14,8,11,10,12,6,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step376682 : Forces 13 101 14 [1,4,0,3,0,8,11,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step417999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418000⟩, True.intro⟩, step418001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302591 : Forces 13 101 13 [1,4,0,3,0,8,11,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376682
  decide +kernel

theorem step210213 : Forces 13 101 12 [1,4,0,3,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step302588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302589⟩, True.intro⟩, step302590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302592 : Forces 13 101 13 [1,4,0,3,0,8,0,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302593 : Forces 13 101 13 [1,4,12,3,0,8,0,10,11,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302594 : Forces 13 101 13 [1,4,0,3,12,8,0,10,11,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418002 : Forces 13 101 15 [1,4,0,3,0,8,12,10,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418003 : Forces 13 101 15 [1,4,14,3,0,8,12,10,11,6,7,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step418004 : Forces 13 101 15 [1,4,0,3,14,8,12,10,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step376683 : Forces 13 101 14 [1,4,0,3,0,8,12,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step418002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418003⟩, True.intro⟩, step418004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302595 : Forces 13 101 13 [1,4,0,3,0,8,12,10,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376683
  decide +kernel

theorem step210214 : Forces 13 101 12 [1,4,0,3,0,8,0,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step302592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302593⟩, True.intro⟩, step302594⟩, True.intro⟩, step302595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134176 : Forces 13 101 11 [1,4,0,3,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step210210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210211⟩, True.intro⟩, step210212⟩, True.intro⟩, step210213⟩, True.intro⟩, step210214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210215 : Forces 13 101 12 [1,4,0,3,0,8,0,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210216 : Forces 13 101 12 [1,4,11,3,0,8,0,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210217 : Forces 13 101 12 [1,4,0,3,11,8,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] ?_
  decide +kernel

theorem step302596 : Forces 13 101 13 [1,4,0,3,0,8,11,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302597 : Forces 13 101 13 [1,4,12,3,0,8,11,0,10,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302598 : Forces 13 101 13 [1,4,0,3,12,8,11,0,10,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302599 : Forces 13 101 13 [1,4,0,3,0,8,11,12,10,6,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210218 : Forces 13 101 12 [1,4,0,3,0,8,11,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step302596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302597⟩, True.intro⟩, step302598⟩, True.intro⟩, True.intro⟩, step302599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302600 : Forces 13 101 13 [1,4,0,3,0,8,0,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302601 : Forces 13 101 13 [1,4,12,3,0,8,0,11,10,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302602 : Forces 13 101 13 [1,4,0,3,12,8,0,11,10,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302603 : Forces 13 101 13 [1,4,0,3,0,8,12,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210219 : Forces 13 101 12 [1,4,0,3,0,8,0,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step302600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302601⟩, True.intro⟩, step302602⟩, True.intro⟩, step302603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134177 : Forces 13 101 11 [1,4,0,3,0,8,0,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step210215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210216⟩, True.intro⟩, step210217⟩, True.intro⟩, step210218⟩, step210219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74432 : Forces 13 101 10 [1,4,0,3,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step134172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134173⟩, True.intro⟩, step134174⟩, True.intro⟩, step134175⟩, step134176⟩, step134177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34875 : Forces 13 101 9 [1,4,0,3,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step74432
  decide +kernel

theorem step134178 : Forces 13 101 11 [1,4,0,3,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134179 : Forces 13 101 11 [1,4,10,3,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134180 : Forces 13 101 11 [1,4,0,3,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210220 : Forces 13 101 12 [1,4,0,3,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step210221 : Forces 13 101 12 [1,4,11,3,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302604 : Forces 13 101 13 [1,4,0,3,11,10,8,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step302605 : Forces 13 101 13 [1,4,12,3,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446606 : Forces 13 101 17 [1,4,0,3,11,10,8,12,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446607 : Forces 13 101 17 [1,4,16,3,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step446608 : Forces 13 101 17 [1,4,0,3,11,10,8,12,16,6,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step438453 : Forces 13 101 16 [1,4,0,3,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step446606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418005 : Forces 13 101 15 [1,4,0,3,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step438453
  decide +kernel

theorem step376684 : Forces 13 101 14 [1,4,0,3,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step418005
  decide +kernel

theorem step302606 : Forces 13 101 13 [1,4,0,3,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376684
  decide +kernel

theorem step302607 : Forces 13 101 13 [1,4,0,3,11,10,8,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step210222 : Forces 13 101 12 [1,4,0,3,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step302604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302606⟩, step302607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302608 : Forces 13 101 13 [1,4,0,3,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302609 : Forces 13 101 13 [1,4,12,3,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302610 : Forces 13 101 13 [1,4,0,3,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302611 : Forces 13 101 13 [1,4,0,3,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step210223 : Forces 13 101 12 [1,4,0,3,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step302608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302609⟩, True.intro⟩, step302610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302612 : Forces 13 101 13 [1,4,0,3,0,10,8,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302613 : Forces 13 101 13 [1,4,12,3,0,10,8,0,11,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302614 : Forces 13 101 13 [1,4,0,3,12,10,8,0,11,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418006 : Forces 13 101 15 [1,4,0,3,0,10,8,12,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418007 : Forces 13 101 15 [1,4,14,3,0,10,8,12,11,6,7,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step418008 : Forces 13 101 15 [1,4,0,3,14,10,8,12,11,6,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step376685 : Forces 13 101 14 [1,4,0,3,0,10,8,12,11,6,7,2] [] Required := by
  refine splitGap ?_ step418006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418007⟩, True.intro⟩, step418008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302615 : Forces 13 101 13 [1,4,0,3,0,10,8,12,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376685
  decide +kernel

theorem step210224 : Forces 13 101 12 [1,4,0,3,0,10,8,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step302612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302613⟩, True.intro⟩, step302614⟩, True.intro⟩, True.intro⟩, step302615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134181 : Forces 13 101 11 [1,4,0,3,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step210220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210221⟩, True.intro⟩, step210222⟩, True.intro⟩, True.intro⟩, step210223⟩, step210224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210225 : Forces 13 101 12 [1,4,0,3,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210226 : Forces 13 101 12 [1,4,11,3,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302616 : Forces 13 101 13 [1,4,0,3,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302617 : Forces 13 101 13 [1,4,12,3,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446609 : Forces 13 101 17 [1,4,0,3,11,12,8,10,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446610 : Forces 13 101 17 [1,4,16,3,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step446611 : Forces 13 101 17 [1,4,0,3,11,12,8,10,16,6,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step438454 : Forces 13 101 16 [1,4,0,3,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step446609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418009 : Forces 13 101 15 [1,4,0,3,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step438454
  decide +kernel

theorem step376686 : Forces 13 101 14 [1,4,0,3,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step418009
  decide +kernel

theorem step302618 : Forces 13 101 13 [1,4,0,3,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376686
  decide +kernel

theorem step302619 : Forces 13 101 13 [1,4,0,3,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210227 : Forces 13 101 12 [1,4,0,3,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step302616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302617⟩, True.intro⟩, True.intro⟩, step302618⟩, True.intro⟩, True.intro⟩, step302619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302620 : Forces 13 101 13 [1,4,0,3,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302621 : Forces 13 101 13 [1,4,12,3,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302622 : Forces 13 101 13 [1,4,0,3,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302623 : Forces 13 101 13 [1,4,0,3,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210228 : Forces 13 101 12 [1,4,0,3,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step302620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302621⟩, True.intro⟩, step302622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210229 : Forces 13 101 12 [1,4,0,3,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134182 : Forces 13 101 11 [1,4,0,3,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step210225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210226⟩, True.intro⟩, step210227⟩, step210228⟩, True.intro⟩, True.intro⟩, step210229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210230 : Forces 13 101 12 [1,4,0,3,0,0,8,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210231 : Forces 13 101 12 [1,4,11,3,0,0,8,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step210232 : Forces 13 101 12 [1,4,0,3,11,0,8,0,10,6,7,2] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x26420e3c6314318824418820c2),(2857,p 0x8420318c)] ?_
  decide +kernel

theorem step302624 : Forces 13 101 13 [1,4,0,3,0,11,8,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302625 : Forces 13 101 13 [1,4,12,3,0,11,8,0,10,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302626 : Forces 13 101 13 [1,4,0,3,12,11,8,0,10,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302627 : Forces 13 101 13 [1,4,0,3,0,11,8,12,10,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step210233 : Forces 13 101 12 [1,4,0,3,0,11,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step302624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302625⟩, True.intro⟩, step302626⟩, True.intro⟩, True.intro⟩, step302627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210234 : Forces 13 101 12 [1,4,0,3,0,0,8,11,10,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134183 : Forces 13 101 11 [1,4,0,3,0,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step210230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210231⟩, True.intro⟩, step210232⟩, step210233⟩, True.intro⟩, step210234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74433 : Forces 13 101 10 [1,4,0,3,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step134178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134179⟩, True.intro⟩, step134180⟩, step134181⟩, True.intro⟩, step134182⟩, step134183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34876 : Forces 13 101 9 [1,4,0,3,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step74433
  decide +kernel

theorem step134184 : Forces 13 101 11 [1,4,0,3,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134185 : Forces 13 101 11 [1,4,10,3,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step134186 : Forces 13 101 11 [1,4,0,3,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step210235 : Forces 13 101 12 [1,4,0,3,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210236 : Forces 13 101 12 [1,4,11,3,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302628 : Forces 13 101 13 [1,4,0,3,11,10,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302629 : Forces 13 101 13 [1,4,12,3,11,10,0,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446612 : Forces 13 101 17 [1,4,0,3,11,10,12,8,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446613 : Forces 13 101 17 [1,4,16,3,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step446614 : Forces 13 101 17 [1,4,0,3,11,10,12,8,16,6,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step438455 : Forces 13 101 16 [1,4,0,3,11,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step446612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418010 : Forces 13 101 15 [1,4,0,3,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step438455
  decide +kernel

theorem step376687 : Forces 13 101 14 [1,4,0,3,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step418010
  decide +kernel

theorem step302630 : Forces 13 101 13 [1,4,0,3,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376687
  decide +kernel

theorem step302631 : Forces 13 101 13 [1,4,0,3,11,10,0,8,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step210237 : Forces 13 101 12 [1,4,0,3,11,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step302628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302630⟩, True.intro⟩, step302631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302632 : Forces 13 101 13 [1,4,0,3,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302633 : Forces 13 101 13 [1,4,12,3,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302634 : Forces 13 101 13 [1,4,0,3,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step418011 : Forces 13 101 15 [1,4,0,3,0,10,11,8,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418012 : Forces 13 101 15 [1,4,14,3,0,10,11,8,12,6,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step418013 : Forces 13 101 15 [1,4,0,3,14,10,11,8,12,6,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step376688 : Forces 13 101 14 [1,4,0,3,0,10,11,8,12,6,7,2] [] Required := by
  refine splitGap ?_ step418011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418012⟩, True.intro⟩, step418013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302635 : Forces 13 101 13 [1,4,0,3,0,10,11,8,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376688
  decide +kernel

theorem step210238 : Forces 13 101 12 [1,4,0,3,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step302632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302633⟩, True.intro⟩, step302634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210239 : Forces 13 101 12 [1,4,0,3,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step134187 : Forces 13 101 11 [1,4,0,3,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step210235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210236⟩, True.intro⟩, step210237⟩, True.intro⟩, step210238⟩, True.intro⟩, step210239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210240 : Forces 13 101 12 [1,4,0,3,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210241 : Forces 13 101 12 [1,4,11,3,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step302636 : Forces 13 101 13 [1,4,0,3,11,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302637 : Forces 13 101 13 [1,4,12,3,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step446615 : Forces 13 101 17 [1,4,0,3,11,12,10,8,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446616 : Forces 13 101 17 [1,4,16,3,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step446617 : Forces 13 101 17 [1,4,0,3,11,12,10,8,16,6,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step438456 : Forces 13 101 16 [1,4,0,3,11,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step446615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418014 : Forces 13 101 15 [1,4,0,3,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step438456
  decide +kernel

theorem step376689 : Forces 13 101 14 [1,4,0,3,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step418014
  decide +kernel

theorem step302638 : Forces 13 101 13 [1,4,0,3,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step376689
  decide +kernel

theorem step302639 : Forces 13 101 13 [1,4,0,3,11,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210242 : Forces 13 101 12 [1,4,0,3,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step302636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302637⟩, True.intro⟩, True.intro⟩, step302638⟩, True.intro⟩, True.intro⟩, step302639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302640 : Forces 13 101 13 [1,4,0,3,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302641 : Forces 13 101 13 [1,4,12,3,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step302642 : Forces 13 101 13 [1,4,0,3,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step302643 : Forces 13 101 13 [1,4,0,3,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210243 : Forces 13 101 12 [1,4,0,3,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step302640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302641⟩, True.intro⟩, step302642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210244 : Forces 13 101 12 [1,4,0,3,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134188 : Forces 13 101 11 [1,4,0,3,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step210240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210241⟩, True.intro⟩, step210242⟩, step210243⟩, True.intro⟩, True.intro⟩, step210244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134189 : Forces 13 101 11 [1,4,0,3,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step74434 : Forces 13 101 10 [1,4,0,3,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step134184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134185⟩, True.intro⟩, step134186⟩, step134187⟩, step134188⟩, True.intro⟩, step134189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34877 : Forces 13 101 9 [1,4,0,3,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step74434
  decide +kernel

theorem step34878 : Forces 13 101 9 [1,4,0,3,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 10003 [(233,p 0xcaa99e39482c418820c2),(1395,p 0xaa679e314824418820c2),(698,p 0x89e6962948),(232,p 0x1e318c)] ?_
  decide +kernel

theorem step15507 : Forces 13 101 8 [1,4,0,3,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step34872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34873⟩, True.intro⟩, step34874⟩, step34875⟩, step34876⟩, step34877⟩, step34878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15508 : Forces 13 101 8 [1,4,0,3,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step15509 : Forces 13 101 8 [1,4,7,3,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x55321081a294a)] ?_
  decide +kernel

theorem step15510 : Forces 13 101 8 [1,4,0,3,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x65955344731439882c518828c2),(2,p 0xaa689e318c),(1,p 0x4210)] ?_
  decide +kernel

end Pure13L101
