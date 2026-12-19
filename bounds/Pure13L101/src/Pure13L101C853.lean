import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32337 : Forces 13 101 9 [1,3,0,0,7,5,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step32338 : Forces 13 101 9 [1,3,8,0,7,5,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step32339 : Forces 13 101 9 [1,3,0,8,7,5,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step32340 : Forces 13 101 9 [1,3,0,0,7,5,8,6,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step68944 : Forces 13 101 10 [1,3,0,0,7,5,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step68945 : Forces 13 101 10 [1,3,9,0,7,5,0,6,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68946 : Forces 13 101 10 [1,3,0,9,7,5,0,6,8,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step68947 : Forces 13 101 10 [1,3,0,0,7,5,9,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step125769 : Forces 13 101 11 [1,3,0,0,7,5,0,6,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125770 : Forces 13 101 11 [1,3,10,0,7,5,0,6,8,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125771 : Forces 13 101 11 [1,3,0,10,7,5,0,6,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125772 : Forces 13 101 11 [1,3,0,0,7,5,10,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125773 : Forces 13 101 11 [1,3,0,0,7,5,0,6,8,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68948 : Forces 13 101 10 [1,3,0,0,7,5,0,6,8,9,0,2] [] Required := by
  refine splitGap ?_ step125769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125770⟩, step125771⟩, True.intro⟩, True.intro⟩, step125772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125773⟩, True.intro⟩
  decide +kernel

theorem step125774 : Forces 13 101 11 [1,3,0,0,7,5,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step125775 : Forces 13 101 11 [1,3,10,0,7,5,0,6,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125776 : Forces 13 101 11 [1,3,0,10,7,5,0,6,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step125777 : Forces 13 101 11 [1,3,0,0,7,5,10,6,8,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step369384 : Forces 13 101 14 [1,3,0,0,7,5,0,6,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step436466 : Forces 13 101 16 [1,3,13,0,7,5,0,6,8,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step436467 : Forces 13 101 16 [1,3,13,15,7,5,0,6,8,10,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step436468 : Forces 13 101 16 [1,3,13,0,7,5,15,6,8,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step414316 : Forces 13 101 15 [1,3,13,0,7,5,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step436466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436467⟩, True.intro⟩, True.intro⟩, step436468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369385 : Forces 13 101 14 [1,3,13,0,7,5,0,6,8,10,9,2] [] Required := by
  refine advance 7 9 ?_ step414316
  decide +kernel

theorem step436469 : Forces 13 101 16 [1,3,0,13,7,5,0,6,8,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436470 : Forces 13 101 16 [1,3,15,13,7,5,0,6,8,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436471 : Forces 13 101 16 [1,3,0,13,7,5,15,6,8,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step414317 : Forces 13 101 15 [1,3,0,13,7,5,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step436469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369386 : Forces 13 101 14 [1,3,0,13,7,5,0,6,8,10,9,2] [] Required := by
  refine advance 7 9 ?_ step414317
  decide +kernel

theorem step369387 : Forces 13 101 14 [1,3,0,0,7,5,13,6,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step289869 : Forces 13 101 13 [1,3,0,0,7,5,0,6,8,10,9,2] [] Required := by
  refine splitGap ?_ step369384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369385⟩, step369386⟩, True.intro⟩, True.intro⟩, step369387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199728 : Forces 13 101 12 [1,3,0,0,7,5,0,6,8,10,9,2] [] Required := by
  refine advance 4 6 ?_ step289869
  decide +kernel

theorem step125778 : Forces 13 101 11 [1,3,0,0,7,5,0,6,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199728
  decide +kernel

theorem step68949 : Forces 13 101 10 [1,3,0,0,7,5,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step125774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125775⟩, step125776⟩, True.intro⟩, True.intro⟩, step125777⟩, True.intro⟩, True.intro⟩, step125778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32341 : Forces 13 101 9 [1,3,0,0,7,5,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step68944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68945⟩, step68946⟩, True.intro⟩, True.intro⟩, step68947⟩, True.intro⟩, True.intro⟩, step68948⟩, step68949⟩, True.intro⟩
  decide +kernel

theorem step68950 : Forces 13 101 10 [1,3,0,0,7,5,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68951 : Forces 13 101 10 [1,3,9,0,7,5,0,6,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68952 : Forces 13 101 10 [1,3,0,9,7,5,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step68953 : Forces 13 101 10 [1,3,0,0,7,5,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125779 : Forces 13 101 11 [1,3,0,0,7,5,0,6,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125780 : Forces 13 101 11 [1,3,10,0,7,5,0,6,9,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125781 : Forces 13 101 11 [1,3,0,10,7,5,0,6,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125782 : Forces 13 101 11 [1,3,0,0,7,5,10,6,9,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step125783 : Forces 13 101 11 [1,3,0,0,7,5,0,6,9,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68954 : Forces 13 101 10 [1,3,0,0,7,5,0,6,9,8,0,2] [] Required := by
  refine splitGap ?_ step125779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125780⟩, step125781⟩, True.intro⟩, True.intro⟩, step125782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125783⟩, True.intro⟩
  decide +kernel

theorem step125784 : Forces 13 101 11 [1,3,0,0,7,5,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step436472 : Forces 13 101 16 [1,3,10,0,7,5,0,6,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445944 : Forces 13 101 17 [1,3,10,15,7,5,0,6,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445945 : Forces 13 101 17 [1,3,10,15,7,5,16,6,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step445946 : Forces 13 101 17 [1,3,10,15,7,5,0,6,16,8,9,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step436473 : Forces 13 101 16 [1,3,10,15,7,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step445944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445945⟩, True.intro⟩, step445946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445947 : Forces 13 101 17 [1,3,10,0,7,5,15,6,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445948 : Forces 13 101 17 [1,3,10,16,7,5,15,6,0,8,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step445949 : Forces 13 101 17 [1,3,10,0,7,5,15,6,16,8,9,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step436474 : Forces 13 101 16 [1,3,10,0,7,5,15,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step445947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445950 : Forces 13 101 17 [1,3,10,0,7,5,0,6,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445951 : Forces 13 101 17 [1,3,10,16,7,5,0,6,15,8,9,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step445952 : Forces 13 101 17 [1,3,10,0,7,5,16,6,15,8,9,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step436475 : Forces 13 101 16 [1,3,10,0,7,5,0,6,15,8,9,2] [] Required := by
  refine splitGap ?_ step445950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445951⟩, True.intro⟩, True.intro⟩, step445952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414318 : Forces 13 101 15 [1,3,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step436472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436473⟩, True.intro⟩, True.intro⟩, step436474⟩, True.intro⟩, step436475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369388 : Forces 13 101 14 [1,3,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step414318
  decide +kernel

theorem step289870 : Forces 13 101 13 [1,3,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step369388
  decide +kernel

theorem step199729 : Forces 13 101 12 [1,3,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step289870
  decide +kernel

theorem step125785 : Forces 13 101 11 [1,3,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199729
  decide +kernel

theorem step125786 : Forces 13 101 11 [1,3,0,10,7,5,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step125787 : Forces 13 101 11 [1,3,0,0,7,5,10,6,0,8,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step369389 : Forces 13 101 14 [1,3,0,0,7,5,0,6,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369390 : Forces 13 101 14 [1,3,13,0,7,5,0,6,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414319 : Forces 13 101 15 [1,3,0,13,7,5,0,6,10,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414320 : Forces 13 101 15 [1,3,14,13,7,5,0,6,10,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414321 : Forces 13 101 15 [1,3,0,13,7,5,14,6,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step369391 : Forces 13 101 14 [1,3,0,13,7,5,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step414319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369392 : Forces 13 101 14 [1,3,0,0,7,5,13,6,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289871 : Forces 13 101 13 [1,3,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step369389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369390⟩, step369391⟩, True.intro⟩, True.intro⟩, step369392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199730 : Forces 13 101 12 [1,3,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine advance 4 6 ?_ step289871
  decide +kernel

theorem step125788 : Forces 13 101 11 [1,3,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199730
  decide +kernel

theorem step68955 : Forces 13 101 10 [1,3,0,0,7,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step125784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125785⟩, step125786⟩, True.intro⟩, True.intro⟩, step125787⟩, True.intro⟩, step125788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32342 : Forces 13 101 9 [1,3,0,0,7,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68951⟩, step68952⟩, True.intro⟩, True.intro⟩, step68953⟩, True.intro⟩, step68954⟩, True.intro⟩, step68955⟩, True.intro⟩
  decide +kernel

theorem step68956 : Forces 13 101 10 [1,3,0,0,7,5,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68957 : Forces 13 101 10 [1,3,9,0,7,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68958 : Forces 13 101 10 [1,3,0,9,7,5,0,6,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step68959 : Forces 13 101 10 [1,3,0,0,7,5,9,6,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199731 : Forces 13 101 12 [1,3,0,0,7,5,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199732 : Forces 13 101 12 [1,3,11,0,7,5,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step199733 : Forces 13 101 12 [1,3,0,11,7,5,0,6,9,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step369393 : Forces 13 101 14 [1,3,0,0,7,5,11,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369394 : Forces 13 101 14 [1,3,13,0,7,5,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step369395 : Forces 13 101 14 [1,3,0,13,7,5,11,6,9,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step369396 : Forces 13 101 14 [1,3,0,0,7,5,11,6,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289872 : Forces 13 101 13 [1,3,0,0,7,5,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step369393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369394⟩, step369395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199734 : Forces 13 101 12 [1,3,0,0,7,5,11,6,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step289872
  decide +kernel

theorem step369397 : Forces 13 101 14 [1,3,0,0,7,5,0,6,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step414322 : Forces 13 101 15 [1,3,13,0,7,5,0,6,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step414323 : Forces 13 101 15 [1,3,13,14,7,5,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step414324 : Forces 13 101 15 [1,3,13,0,7,5,14,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step369398 : Forces 13 101 14 [1,3,13,0,7,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step414322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414323⟩, True.intro⟩, True.intro⟩, step414324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369399 : Forces 13 101 14 [1,3,0,13,7,5,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step369400 : Forces 13 101 14 [1,3,0,0,7,5,13,6,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step289873 : Forces 13 101 13 [1,3,0,0,7,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step369397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369398⟩, step369399⟩, True.intro⟩, True.intro⟩, step369400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199735 : Forces 13 101 12 [1,3,0,0,7,5,0,6,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step289873
  decide +kernel

theorem step125789 : Forces 13 101 11 [1,3,0,0,7,5,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step199731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199732⟩, step199733⟩, True.intro⟩, True.intro⟩, step199734⟩, True.intro⟩, True.intro⟩, step199735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68960 : Forces 13 101 10 [1,3,0,0,7,5,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125789
  decide +kernel

theorem step199736 : Forces 13 101 12 [1,3,0,0,7,5,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step369401 : Forces 13 101 14 [1,3,11,0,7,5,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445953 : Forces 13 101 17 [1,3,11,13,7,5,0,6,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445954 : Forces 13 101 17 [1,3,11,13,7,5,16,6,0,9,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step445955 : Forces 13 101 17 [1,3,11,13,7,5,0,6,16,9,8,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step436476 : Forces 13 101 16 [1,3,11,13,7,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step445953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445954⟩, True.intro⟩, step445955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414325 : Forces 13 101 15 [1,3,11,13,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step436476
  decide +kernel

theorem step369402 : Forces 13 101 14 [1,3,11,13,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step414325
  decide +kernel

theorem step369403 : Forces 13 101 14 [1,3,11,0,7,5,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step369404 : Forces 13 101 14 [1,3,11,0,7,5,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step289874 : Forces 13 101 13 [1,3,11,0,7,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step369401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369402⟩, True.intro⟩, True.intro⟩, step369403⟩, True.intro⟩, step369404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199737 : Forces 13 101 12 [1,3,11,0,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step289874
  decide +kernel

theorem step369405 : Forces 13 101 14 [1,3,0,11,7,5,0,6,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369406 : Forces 13 101 14 [1,3,13,11,7,5,0,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369407 : Forces 13 101 14 [1,3,0,11,7,5,13,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step369408 : Forces 13 101 14 [1,3,0,11,7,5,0,6,13,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step289875 : Forces 13 101 13 [1,3,0,11,7,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step369405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369407⟩, True.intro⟩, step369408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199738 : Forces 13 101 12 [1,3,0,11,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step289875
  decide +kernel

theorem step199739 : Forces 13 101 12 [1,3,0,0,7,5,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step199740 : Forces 13 101 12 [1,3,0,0,7,5,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125790 : Forces 13 101 11 [1,3,0,0,7,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step199736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199737⟩, step199738⟩, True.intro⟩, True.intro⟩, step199739⟩, True.intro⟩, step199740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68961 : Forces 13 101 10 [1,3,0,0,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125790
  decide +kernel

theorem step32343 : Forces 13 101 9 [1,3,0,0,7,5,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68957⟩, step68958⟩, True.intro⟩, True.intro⟩, step68959⟩, True.intro⟩, step68960⟩, step68961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14478 : Forces 13 101 8 [1,3,0,0,7,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32338⟩, step32339⟩, True.intro⟩, True.intro⟩, step32340⟩, True.intro⟩, step32341⟩, step32342⟩, step32343⟩, True.intro⟩
  decide +kernel

theorem step32344 : Forces 13 101 9 [1,3,0,0,0,5,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32345 : Forces 13 101 9 [1,3,8,0,0,5,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step68962 : Forces 13 101 10 [1,3,0,8,0,5,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68963 : Forces 13 101 10 [1,3,9,8,0,5,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step68964 : Forces 13 101 10 [1,3,0,8,9,5,7,6,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step68965 : Forces 13 101 10 [1,3,0,8,0,5,7,6,9,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step125791 : Forces 13 101 11 [1,3,0,8,0,5,7,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125792 : Forces 13 101 11 [1,3,10,8,0,5,7,6,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step125793 : Forces 13 101 11 [1,3,0,8,10,5,7,6,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step125794 : Forces 13 101 11 [1,3,0,8,0,5,7,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step125795 : Forces 13 101 11 [1,3,0,8,0,5,7,6,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68966 : Forces 13 101 10 [1,3,0,8,0,5,7,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step125791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125792⟩, True.intro⟩, step125793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125794⟩, True.intro⟩, step125795⟩, True.intro⟩
  decide +kernel

theorem step125796 : Forces 13 101 11 [1,3,0,8,0,5,7,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step125797 : Forces 13 101 11 [1,3,10,8,0,5,7,6,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step125798 : Forces 13 101 11 [1,3,0,8,10,5,7,6,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step125799 : Forces 13 101 11 [1,3,0,8,0,5,7,6,10,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step414326 : Forces 13 101 15 [1,3,0,8,0,5,7,6,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414327 : Forces 13 101 15 [1,3,14,8,0,5,7,6,0,10,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414328 : Forces 13 101 15 [1,3,0,8,14,5,7,6,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step436477 : Forces 13 101 16 [1,3,0,8,0,5,7,6,14,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436478 : Forces 13 101 16 [1,3,15,8,0,5,7,6,14,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436479 : Forces 13 101 16 [1,3,0,8,15,5,7,6,14,10,9,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step414329 : Forces 13 101 15 [1,3,0,8,0,5,7,6,14,10,9,2] [] Required := by
  refine splitGap ?_ step436477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436478⟩, True.intro⟩, step436479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369409 : Forces 13 101 14 [1,3,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine splitGap ?_ step414326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414327⟩, True.intro⟩, step414328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289876 : Forces 13 101 13 [1,3,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step369409
  decide +kernel

theorem step199741 : Forces 13 101 12 [1,3,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step289876
  decide +kernel

theorem step125800 : Forces 13 101 11 [1,3,0,8,0,5,7,6,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199741
  decide +kernel

theorem step68967 : Forces 13 101 10 [1,3,0,8,0,5,7,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step125796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125797⟩, True.intro⟩, step125798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125799⟩, step125800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32346 : Forces 13 101 9 [1,3,0,8,0,5,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68963⟩, True.intro⟩, step68964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68965⟩, step68966⟩, step68967⟩, True.intro⟩
  decide +kernel

theorem step32347 : Forces 13 101 9 [1,3,0,0,8,5,7,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step32348 : Forces 13 101 9 [1,3,0,0,0,5,7,6,8,0,0,2] [] Required := by
  refine priced 10006 [(189,p 0x659314918a40c51c628c4d344718838c2),(786,p 0x32c98a48a520528e44d24418820c2),(63,p 0xcb252923cb24418820c2),(629,p 0x3252943491c318818c2),(754,p 0xc5ac2108)] ?_
  decide +kernel

theorem step68968 : Forces 13 101 10 [1,3,0,0,0,5,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step68969 : Forces 13 101 10 [1,3,9,0,0,5,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step125801 : Forces 13 101 11 [1,3,0,9,0,5,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125802 : Forces 13 101 11 [1,3,10,9,0,5,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step125803 : Forces 13 101 11 [1,3,0,9,10,5,7,6,0,8,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step125804 : Forces 13 101 11 [1,3,0,9,0,5,7,6,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step125805 : Forces 13 101 11 [1,3,0,9,0,5,7,6,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68970 : Forces 13 101 10 [1,3,0,9,0,5,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step125801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125802⟩, True.intro⟩, step125803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125804⟩, True.intro⟩, step125805⟩, True.intro⟩
  decide +kernel

theorem step68971 : Forces 13 101 10 [1,3,0,0,9,5,7,6,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step68972 : Forces 13 101 10 [1,3,0,0,0,5,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step125806 : Forces 13 101 11 [1,3,0,0,0,5,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step125807 : Forces 13 101 11 [1,3,10,0,0,5,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step414330 : Forces 13 101 15 [1,3,0,10,0,5,7,6,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414331 : Forces 13 101 15 [1,3,14,10,0,5,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414332 : Forces 13 101 15 [1,3,0,10,14,5,7,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414333 : Forces 13 101 15 [1,3,0,10,0,5,7,6,14,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step369410 : Forces 13 101 14 [1,3,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step414330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414331⟩, True.intro⟩, step414332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289877 : Forces 13 101 13 [1,3,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step369410
  decide +kernel

theorem step199742 : Forces 13 101 12 [1,3,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step289877
  decide +kernel

theorem step125808 : Forces 13 101 11 [1,3,0,10,0,5,7,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199742
  decide +kernel

theorem step125809 : Forces 13 101 11 [1,3,0,0,10,5,7,6,0,8,9,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step125810 : Forces 13 101 11 [1,3,0,0,0,5,7,6,10,8,9,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step68973 : Forces 13 101 10 [1,3,0,0,0,5,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step125806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125807⟩, step125808⟩, step125809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32349 : Forces 13 101 9 [1,3,0,0,0,5,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68969⟩, step68970⟩, step68971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68972⟩, True.intro⟩, step68973⟩, True.intro⟩
  decide +kernel

theorem step68974 : Forces 13 101 10 [1,3,0,0,0,5,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step68975 : Forces 13 101 10 [1,3,9,0,0,5,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step199743 : Forces 13 101 12 [1,3,0,9,0,5,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199744 : Forces 13 101 12 [1,3,11,9,0,5,7,6,0,0,8,2] [] Required := by
  refine priced 9 [(2,p 0xca64a5025271e2948),(1,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step414334 : Forces 13 101 15 [1,3,0,9,11,5,7,6,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step414335 : Forces 13 101 15 [1,3,14,9,11,5,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414336 : Forces 13 101 15 [1,3,0,9,11,5,7,6,14,0,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step436480 : Forces 13 101 16 [1,3,0,9,11,5,7,6,0,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436481 : Forces 13 101 16 [1,3,15,9,11,5,7,6,0,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436482 : Forces 13 101 16 [1,3,0,9,11,5,7,6,15,14,8,2] [] Required := by
  refine collision 4 8 8 10 29 ?_
  decide +kernel

theorem step414337 : Forces 13 101 15 [1,3,0,9,11,5,7,6,0,14,8,2] [] Required := by
  refine splitGap ?_ step436480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369411 : Forces 13 101 14 [1,3,0,9,11,5,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step414334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414336⟩, step414337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289878 : Forces 13 101 13 [1,3,0,9,11,5,7,6,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step369411
  decide +kernel

theorem step199745 : Forces 13 101 12 [1,3,0,9,11,5,7,6,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289878
  decide +kernel

theorem step414338 : Forces 13 101 15 [1,3,0,9,0,5,7,6,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414339 : Forces 13 101 15 [1,3,14,9,0,5,7,6,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step436483 : Forces 13 101 16 [1,3,0,9,14,5,7,6,11,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436484 : Forces 13 101 16 [1,3,15,9,14,5,7,6,11,0,8,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step436485 : Forces 13 101 16 [1,3,0,9,14,5,7,6,11,15,8,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step414340 : Forces 13 101 15 [1,3,0,9,14,5,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step436483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414341 : Forces 13 101 15 [1,3,0,9,0,5,7,6,11,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step369412 : Forces 13 101 14 [1,3,0,9,0,5,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step414338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414339⟩, True.intro⟩, step414340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289879 : Forces 13 101 13 [1,3,0,9,0,5,7,6,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step369412
  decide +kernel

theorem step199746 : Forces 13 101 12 [1,3,0,9,0,5,7,6,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289879
  decide +kernel

theorem step414342 : Forces 13 101 15 [1,3,0,9,0,5,7,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414343 : Forces 13 101 15 [1,3,14,9,0,5,7,6,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414344 : Forces 13 101 15 [1,3,0,9,14,5,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step436486 : Forces 13 101 16 [1,3,0,9,0,5,7,6,14,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436487 : Forces 13 101 16 [1,3,15,9,0,5,7,6,14,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436488 : Forces 13 101 16 [1,3,0,9,15,5,7,6,14,11,8,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step414345 : Forces 13 101 15 [1,3,0,9,0,5,7,6,14,11,8,2] [] Required := by
  refine splitGap ?_ step436486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436487⟩, True.intro⟩, step436488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369413 : Forces 13 101 14 [1,3,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step414342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414343⟩, True.intro⟩, step414344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289880 : Forces 13 101 13 [1,3,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step369413
  decide +kernel

theorem step199747 : Forces 13 101 12 [1,3,0,9,0,5,7,6,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step289880
  decide +kernel

theorem step125811 : Forces 13 101 11 [1,3,0,9,0,5,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step199743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199744⟩, True.intro⟩, step199745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199746⟩, step199747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68976 : Forces 13 101 10 [1,3,0,9,0,5,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125811
  decide +kernel

theorem step68977 : Forces 13 101 10 [1,3,0,0,9,5,7,6,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step68978 : Forces 13 101 10 [1,3,0,0,0,5,7,6,9,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step199748 : Forces 13 101 12 [1,3,0,0,0,5,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step199749 : Forces 13 101 12 [1,3,11,0,0,5,7,6,0,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x2a525025271e58841842082102),(1,p 0x1525281a48841842082102),(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step414346 : Forces 13 101 15 [1,3,0,11,0,5,7,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414347 : Forces 13 101 15 [1,3,14,11,0,5,7,6,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414348 : Forces 13 101 15 [1,3,0,11,14,5,7,6,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414349 : Forces 13 101 15 [1,3,0,11,0,5,7,6,14,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step369414 : Forces 13 101 14 [1,3,0,11,0,5,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step414346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414347⟩, True.intro⟩, step414348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289881 : Forces 13 101 13 [1,3,0,11,0,5,7,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step369414
  decide +kernel

theorem step199750 : Forces 13 101 12 [1,3,0,11,0,5,7,6,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step289881
  decide +kernel

theorem step199751 : Forces 13 101 12 [1,3,0,0,11,5,7,6,0,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step199752 : Forces 13 101 12 [1,3,0,0,0,5,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125812 : Forces 13 101 11 [1,3,0,0,0,5,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step199748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199749⟩, step199750⟩, step199751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68979 : Forces 13 101 10 [1,3,0,0,0,5,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125812
  decide +kernel

theorem step32350 : Forces 13 101 9 [1,3,0,0,0,5,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step68974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68975⟩, step68976⟩, step68977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68978⟩, step68979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14479 : Forces 13 101 8 [1,3,0,0,0,5,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32345⟩, step32346⟩, step32347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32348⟩, step32349⟩, step32350⟩, True.intro⟩
  decide +kernel

end Pure13L101
