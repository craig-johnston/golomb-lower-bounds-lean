import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37955 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step37956 : Forces 14 118 11 [1,6,10,0,4,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step71700 : Forces 14 118 12 [1,6,0,10,4,0,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step71701 : Forces 14 118 12 [1,6,11,10,4,0,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step71702 : Forces 14 118 12 [1,6,0,10,4,11,0,8,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118540 : Forces 14 118 13 [1,6,0,10,4,0,11,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118541 : Forces 14 118 13 [1,6,12,10,4,0,11,8,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118542 : Forces 14 118 13 [1,6,0,10,4,12,11,8,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step118543 : Forces 14 118 13 [1,6,0,10,4,0,11,8,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118544 : Forces 14 118 13 [1,6,0,10,4,0,11,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71703 : Forces 14 118 12 [1,6,0,10,4,0,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118541⟩, True.intro⟩, True.intro⟩, step118542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118543⟩, step118544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71704 : Forces 14 118 12 [1,6,0,10,4,0,0,8,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step71705 : Forces 14 118 12 [1,6,0,10,4,0,0,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37957 : Forces 14 118 11 [1,6,0,10,4,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71701⟩, True.intro⟩, True.intro⟩, step71702⟩, step71703⟩, True.intro⟩, True.intro⟩, step71704⟩, step71705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71706 : Forces 14 118 12 [1,6,0,0,4,10,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step71707 : Forces 14 118 12 [1,6,11,0,4,10,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step71708 : Forces 14 118 12 [1,6,0,11,4,10,0,8,9,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118545 : Forces 14 118 13 [1,6,0,0,4,10,11,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step118546 : Forces 14 118 13 [1,6,12,0,4,10,11,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118547 : Forces 14 118 13 [1,6,0,12,4,10,11,8,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step118548 : Forces 14 118 13 [1,6,0,0,4,10,11,8,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118549 : Forces 14 118 13 [1,6,0,0,4,10,11,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71709 : Forces 14 118 12 [1,6,0,0,4,10,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118546⟩, step118547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118548⟩, step118549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71710 : Forces 14 118 12 [1,6,0,0,4,10,0,8,9,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step71711 : Forces 14 118 12 [1,6,0,0,4,10,0,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37958 : Forces 14 118 11 [1,6,0,0,4,10,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71707⟩, step71708⟩, True.intro⟩, True.intro⟩, step71709⟩, True.intro⟩, True.intro⟩, step71710⟩, step71711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71712 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71713 : Forces 14 118 12 [1,6,11,0,4,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step118550 : Forces 14 118 13 [1,6,0,11,4,0,10,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118551 : Forces 14 118 13 [1,6,12,11,4,0,10,8,9,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step118552 : Forces 14 118 13 [1,6,0,11,4,12,10,8,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118553 : Forces 14 118 13 [1,6,0,11,4,0,10,8,9,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118554 : Forces 14 118 13 [1,6,0,11,4,0,10,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71714 : Forces 14 118 12 [1,6,0,11,4,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118551⟩, True.intro⟩, True.intro⟩, step118552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118553⟩, step118554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118555 : Forces 14 118 13 [1,6,0,0,4,11,10,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step118556 : Forces 14 118 13 [1,6,12,0,4,11,10,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118557 : Forces 14 118 13 [1,6,0,12,4,11,10,8,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118558 : Forces 14 118 13 [1,6,0,0,4,11,10,8,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118559 : Forces 14 118 13 [1,6,0,0,4,11,10,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71715 : Forces 14 118 12 [1,6,0,0,4,11,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118556⟩, step118557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118558⟩, step118559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71716 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step118560 : Forces 14 118 13 [1,6,0,0,4,0,10,8,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118561 : Forces 14 118 13 [1,6,12,0,4,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118562 : Forces 14 118 13 [1,6,0,12,4,0,10,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118563 : Forces 14 118 13 [1,6,0,0,4,12,10,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118564 : Forces 14 118 13 [1,6,0,0,4,0,10,8,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step71717 : Forces 14 118 12 [1,6,0,0,4,0,10,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step118560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118561⟩, step118562⟩, True.intro⟩, step118563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37959 : Forces 14 118 11 [1,6,0,0,4,0,10,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71713⟩, step71714⟩, True.intro⟩, step71715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71716⟩, step71717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37960 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step37961 : Forces 14 118 11 [1,6,0,0,4,0,0,8,9,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0x366a9235482a992628f34518828c2),(1000,p 0x294a2268c628b1c318818c2),(333,p 0x529444d18c51618c6)] ?_
  decide +kernel

theorem step20416 : Forces 14 118 10 [1,6,0,0,4,0,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37956⟩, step37957⟩, True.intro⟩, step37958⟩, step37959⟩, True.intro⟩, True.intro⟩, step37960⟩, step37961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37962 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step71718 : Forces 14 118 12 [1,6,10,0,4,0,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71719 : Forces 14 118 12 [1,6,10,11,4,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step118565 : Forces 14 118 13 [1,6,10,0,4,11,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118566 : Forces 14 118 13 [1,6,10,12,4,11,0,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153093 : Forces 14 118 14 [1,6,10,0,4,11,12,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153094 : Forces 14 118 14 [1,6,10,13,4,11,12,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step169899 : Forces 14 118 15 [1,6,10,0,4,11,12,8,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169900 : Forces 14 118 15 [1,6,10,14,4,11,12,8,13,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step169901 : Forces 14 118 15 [1,6,10,0,4,11,12,8,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153095 : Forces 14 118 14 [1,6,10,0,4,11,12,8,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step169899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153096 : Forces 14 118 14 [1,6,10,0,4,11,12,8,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118567 : Forces 14 118 13 [1,6,10,0,4,11,12,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step153093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153095⟩, True.intro⟩, step153096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153097 : Forces 14 118 14 [1,6,10,0,4,11,0,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153098 : Forces 14 118 14 [1,6,10,13,4,11,0,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step153099 : Forces 14 118 14 [1,6,10,0,4,11,13,8,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153100 : Forces 14 118 14 [1,6,10,0,4,11,0,8,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118568 : Forces 14 118 13 [1,6,10,0,4,11,0,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153098⟩, True.intro⟩, True.intro⟩, step153099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118569 : Forces 14 118 13 [1,6,10,0,4,11,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71720 : Forces 14 118 12 [1,6,10,0,4,11,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118566⟩, True.intro⟩, True.intro⟩, step118567⟩, True.intro⟩, step118568⟩, True.intro⟩, step118569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118570 : Forces 14 118 13 [1,6,10,0,4,0,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118571 : Forces 14 118 13 [1,6,10,12,4,0,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118572 : Forces 14 118 13 [1,6,10,0,4,12,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153101 : Forces 14 118 14 [1,6,10,0,4,0,11,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153102 : Forces 14 118 14 [1,6,10,13,4,0,11,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step153103 : Forces 14 118 14 [1,6,10,0,4,13,11,8,12,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153104 : Forces 14 118 14 [1,6,10,0,4,0,11,8,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118573 : Forces 14 118 13 [1,6,10,0,4,0,11,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153102⟩, True.intro⟩, step153103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118574 : Forces 14 118 13 [1,6,10,0,4,0,11,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71721 : Forces 14 118 12 [1,6,10,0,4,0,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118571⟩, True.intro⟩, step118572⟩, True.intro⟩, True.intro⟩, step118573⟩, True.intro⟩, step118574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118575 : Forces 14 118 13 [1,6,10,0,4,0,0,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118576 : Forces 14 118 13 [1,6,10,12,4,0,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step118577 : Forces 14 118 13 [1,6,10,0,4,12,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step118578 : Forces 14 118 13 [1,6,10,0,4,0,12,8,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118579 : Forces 14 118 13 [1,6,10,0,4,0,0,8,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71722 : Forces 14 118 12 [1,6,10,0,4,0,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118576⟩, True.intro⟩, step118577⟩, step118578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71723 : Forces 14 118 12 [1,6,10,0,4,0,0,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step37963 : Forces 14 118 11 [1,6,10,0,4,0,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71719⟩, True.intro⟩, step71720⟩, step71721⟩, True.intro⟩, step71722⟩, True.intro⟩, step71723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37964 : Forces 14 118 11 [1,6,0,10,4,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step71724 : Forces 14 118 12 [1,6,0,0,4,10,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step118580 : Forces 14 118 13 [1,6,11,0,4,10,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118581 : Forces 14 118 13 [1,6,11,12,4,10,0,8,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153105 : Forces 14 118 14 [1,6,11,0,4,10,12,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153106 : Forces 14 118 14 [1,6,11,13,4,10,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step153107 : Forces 14 118 14 [1,6,11,0,4,10,12,8,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step153108 : Forces 14 118 14 [1,6,11,0,4,10,12,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118582 : Forces 14 118 13 [1,6,11,0,4,10,12,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step153105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153107⟩, True.intro⟩, step153108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153109 : Forces 14 118 14 [1,6,11,0,4,10,0,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153110 : Forces 14 118 14 [1,6,11,13,4,10,0,8,12,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153111 : Forces 14 118 14 [1,6,11,0,4,10,13,8,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153112 : Forces 14 118 14 [1,6,11,0,4,10,0,8,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118583 : Forces 14 118 13 [1,6,11,0,4,10,0,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step153109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153110⟩, True.intro⟩, True.intro⟩, step153111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118584 : Forces 14 118 13 [1,6,11,0,4,10,0,8,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71725 : Forces 14 118 12 [1,6,11,0,4,10,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118581⟩, True.intro⟩, True.intro⟩, step118582⟩, True.intro⟩, step118583⟩, True.intro⟩, step118584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71726 : Forces 14 118 12 [1,6,0,11,4,10,0,8,0,9,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step118585 : Forces 14 118 13 [1,6,0,0,4,10,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118586 : Forces 14 118 13 [1,6,12,0,4,10,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118587 : Forces 14 118 13 [1,6,0,12,4,10,11,8,0,9,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118588 : Forces 14 118 13 [1,6,0,0,4,10,11,8,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118589 : Forces 14 118 13 [1,6,0,0,4,10,11,8,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step71727 : Forces 14 118 12 [1,6,0,0,4,10,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118586⟩, step118587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118588⟩, True.intro⟩, step118589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71728 : Forces 14 118 12 [1,6,0,0,4,10,0,8,11,9,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71729 : Forces 14 118 12 [1,6,0,0,4,10,0,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37965 : Forces 14 118 11 [1,6,0,0,4,10,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71725⟩, step71726⟩, True.intro⟩, True.intro⟩, step71727⟩, True.intro⟩, step71728⟩, True.intro⟩, step71729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71730 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71731 : Forces 14 118 12 [1,6,11,0,4,0,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step118590 : Forces 14 118 13 [1,6,0,11,4,0,10,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step118591 : Forces 14 118 13 [1,6,12,11,4,0,10,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118592 : Forces 14 118 13 [1,6,0,11,4,12,10,8,0,9,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118593 : Forces 14 118 13 [1,6,0,11,4,0,10,8,12,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118594 : Forces 14 118 13 [1,6,0,11,4,0,10,8,0,9,12,3,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step71732 : Forces 14 118 12 [1,6,0,11,4,0,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118591⟩, True.intro⟩, True.intro⟩, step118592⟩, True.intro⟩, True.intro⟩, step118593⟩, True.intro⟩, step118594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118595 : Forces 14 118 13 [1,6,0,0,4,11,10,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118596 : Forces 14 118 13 [1,6,12,0,4,11,10,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118597 : Forces 14 118 13 [1,6,0,12,4,11,10,8,0,9,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118598 : Forces 14 118 13 [1,6,0,0,4,11,10,8,12,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118599 : Forces 14 118 13 [1,6,0,0,4,11,10,8,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71733 : Forces 14 118 12 [1,6,0,0,4,11,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118596⟩, step118597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118598⟩, True.intro⟩, step118599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118600 : Forces 14 118 13 [1,6,0,0,4,0,10,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118601 : Forces 14 118 13 [1,6,12,0,4,0,10,8,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118602 : Forces 14 118 13 [1,6,0,12,4,0,10,8,11,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118603 : Forces 14 118 13 [1,6,0,0,4,12,10,8,11,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f34518828c2)] ?_
  decide +kernel

theorem step118604 : Forces 14 118 13 [1,6,0,0,4,0,10,8,11,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step71734 : Forces 14 118 12 [1,6,0,0,4,0,10,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118601⟩, step118602⟩, True.intro⟩, step118603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118605 : Forces 14 118 13 [1,6,0,0,4,0,10,8,0,9,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118606 : Forces 14 118 13 [1,6,12,0,4,0,10,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118607 : Forces 14 118 13 [1,6,0,12,4,0,10,8,0,9,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118608 : Forces 14 118 13 [1,6,0,0,4,12,10,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118609 : Forces 14 118 13 [1,6,0,0,4,0,10,8,12,9,11,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step71735 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step118605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118606⟩, step118607⟩, True.intro⟩, step118608⟩, True.intro⟩, True.intro⟩, step118609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37966 : Forces 14 118 11 [1,6,0,0,4,0,10,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71731⟩, step71732⟩, True.intro⟩, step71733⟩, True.intro⟩, True.intro⟩, step71734⟩, True.intro⟩, step71735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71736 : Forces 14 118 12 [1,6,0,0,4,0,0,8,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step71737 : Forces 14 118 12 [1,6,11,0,4,0,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step71738 : Forces 14 118 12 [1,6,0,11,4,0,0,8,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step71739 : Forces 14 118 12 [1,6,0,0,4,11,0,8,10,9,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step71740 : Forces 14 118 12 [1,6,0,0,4,0,11,8,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step71741 : Forces 14 118 12 [1,6,0,0,4,0,0,8,10,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step37967 : Forces 14 118 11 [1,6,0,0,4,0,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step71736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71737⟩, step71738⟩, True.intro⟩, step71739⟩, step71740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37968 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,9,10,3,2] [] Required := by
  refine priced 80 [(2,p 0x1b31282a990629134518828c2),(4,p 0x1b292826890628f2c518828c2),(5,p 0x1525282278e628b1c318818c2),(3,p 0x1525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step20417 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37963⟩, step37964⟩, True.intro⟩, step37965⟩, step37966⟩, True.intro⟩, step37967⟩, True.intro⟩, step37968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37969 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step37970 : Forces 14 118 11 [1,6,10,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step37971 : Forces 14 118 11 [1,6,0,10,4,0,0,8,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step37972 : Forces 14 118 11 [1,6,0,0,4,10,0,8,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step71742 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71743 : Forces 14 118 12 [1,6,11,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71744 : Forces 14 118 12 [1,6,0,11,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step71745 : Forces 14 118 12 [1,6,0,0,4,11,10,8,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step153113 : Forces 14 118 14 [1,6,0,0,4,0,10,8,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153114 : Forces 14 118 14 [1,6,13,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step153115 : Forces 14 118 14 [1,6,0,13,4,0,10,8,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step153116 : Forces 14 118 14 [1,6,0,0,4,13,10,8,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step153117 : Forces 14 118 14 [1,6,0,0,4,0,10,8,11,13,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x990628d2c518820c2)] ?_
  decide +kernel

theorem step118610 : Forces 14 118 13 [1,6,0,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step153113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153114⟩, step153115⟩, True.intro⟩, step153116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71746 : Forces 14 118 12 [1,6,0,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118610
  decide +kernel

theorem step71747 : Forces 14 118 12 [1,6,0,0,4,0,10,8,0,11,9,3,2] [] Required := by
  refine priced 9998 [(526,p 0xd96940a49c890628f2c518828c2),(527,p 0x5494a078e628b24318818c2),(526,p 0x5494a078e628b1c318818c2),(526,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step37973 : Forces 14 118 11 [1,6,0,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step71742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71743⟩, step71744⟩, True.intro⟩, step71745⟩, True.intro⟩, True.intro⟩, step71746⟩, step71747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37974 : Forces 14 118 11 [1,6,0,0,4,0,0,8,10,0,9,3,2] [] Required := by
  refine priced 10004 [(667,p 0x366a9235482a992628f34518828c2),(1000,p 0x294a2268c628b1c318818c2),(333,p 0x529444d18c51618c6)] ?_
  decide +kernel

theorem step37975 : Forces 14 118 11 [1,6,0,0,4,0,0,8,0,10,9,3,2] [] Required := by
  refine priced 80 [(2,p 0x1b31282a990629134518828c2),(4,p 0x1b292826890628f2c518828c2),(5,p 0x1525282278e628b1c318818c2),(3,p 0x1525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step20418 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37970⟩, step37971⟩, True.intro⟩, step37972⟩, step37973⟩, True.intro⟩, step37974⟩, step37975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20419 : Forces 14 118 10 [1,6,0,0,4,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
