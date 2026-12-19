import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46018 : Forces 13 101 9 [3,1,0,0,5,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46019 : Forces 13 101 9 [3,1,8,0,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(175,p 0x65964c4a0a94730939478c41862083102),(439,p 0x65964c4a0a94730939468c41862083102),(175,p 0x65964a4a0992730839468c41862083102),(307,p 0xcaa992940739c2108),(44,p 0xc94a50739c2108),(1316,p 0x64a52839ce),(351,p 0x325294)] ?_
  decide +kernel

theorem step46020 : Forces 13 101 9 [3,1,0,8,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46021 : Forces 13 101 9 [3,1,0,0,5,6,8,7,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46022 : Forces 13 101 9 [3,1,0,0,5,6,0,7,8,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314918a41528e612728f34618828c2),(286,p 0x659314918a41524e612728d34618828c2),(286,p 0x3252941ce70e18c4),(571,p 0x325294)] ?_
  decide +kernel

theorem step94397 : Forces 13 101 10 [3,1,0,0,5,6,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94398 : Forces 13 101 10 [3,1,9,0,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step94399 : Forces 13 101 10 [3,1,0,9,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94400 : Forces 13 101 10 [3,1,0,0,5,6,9,7,0,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94401 : Forces 13 101 10 [3,1,0,0,5,6,0,7,9,8,0,2] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step94402 : Forces 13 101 10 [3,1,0,0,5,6,0,7,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46023 : Forces 13 101 9 [3,1,0,0,5,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94398⟩, step94399⟩, True.intro⟩, True.intro⟩, step94400⟩, True.intro⟩, step94401⟩, True.intro⟩, step94402⟩, True.intro⟩
  decide +kernel

theorem step94403 : Forces 13 101 10 [3,1,0,0,5,6,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94404 : Forces 13 101 10 [3,1,9,0,5,6,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94405 : Forces 13 101 10 [3,1,0,9,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94406 : Forces 13 101 10 [3,1,0,0,5,6,9,7,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step338109 : Forces 13 101 13 [3,1,0,0,5,6,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step338110 : Forces 13 101 13 [3,1,12,0,5,6,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338111 : Forces 13 101 13 [3,1,0,12,5,6,0,7,9,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step397866 : Forces 13 101 14 [3,1,0,0,5,6,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step397867 : Forces 13 101 14 [3,1,13,0,5,6,12,7,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step397868 : Forces 13 101 14 [3,1,0,13,5,6,12,7,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step397869 : Forces 13 101 14 [3,1,0,0,5,6,12,7,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step338112 : Forces 13 101 13 [3,1,0,0,5,6,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step397866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397867⟩, step397868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397870 : Forces 13 101 14 [3,1,0,0,5,6,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443462 : Forces 13 101 16 [3,1,13,0,5,6,0,7,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443463 : Forces 13 101 16 [3,1,13,15,5,6,0,7,9,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step443464 : Forces 13 101 16 [3,1,13,0,5,6,15,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step429791 : Forces 13 101 15 [3,1,13,0,5,6,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step443462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443463⟩, True.intro⟩, True.intro⟩, step443464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397871 : Forces 13 101 14 [3,1,13,0,5,6,0,7,9,12,8,2] [] Required := by
  refine advance 1 3 ?_ step429791
  decide +kernel

theorem step397872 : Forces 13 101 14 [3,1,0,13,5,6,0,7,9,12,8,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step397873 : Forces 13 101 14 [3,1,0,0,5,6,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step338113 : Forces 13 101 13 [3,1,0,0,5,6,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step397870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397871⟩, step397872⟩, True.intro⟩, True.intro⟩, step397873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242405 : Forces 13 101 12 [3,1,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step338109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338110⟩, step338111⟩, True.intro⟩, True.intro⟩, step338112⟩, True.intro⟩, True.intro⟩, step338113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158679 : Forces 13 101 11 [3,1,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step242405
  decide +kernel

theorem step94407 : Forces 13 101 10 [3,1,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158679
  decide +kernel

theorem step338114 : Forces 13 101 13 [3,1,0,0,5,6,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step429792 : Forces 13 101 15 [3,1,12,0,5,6,0,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step429793 : Forces 13 101 15 [3,1,12,14,5,6,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step443465 : Forces 13 101 16 [3,1,12,0,5,6,14,7,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step443466 : Forces 13 101 16 [3,1,12,15,5,6,14,7,0,9,8,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step443467 : Forces 13 101 16 [3,1,12,0,5,6,14,7,15,9,8,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step429794 : Forces 13 101 15 [3,1,12,0,5,6,14,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step443465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443468 : Forces 13 101 16 [3,1,12,0,5,6,0,7,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443469 : Forces 13 101 16 [3,1,12,15,5,6,0,7,14,9,8,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step443470 : Forces 13 101 16 [3,1,12,0,5,6,15,7,14,9,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step429795 : Forces 13 101 15 [3,1,12,0,5,6,0,7,14,9,8,2] [] Required := by
  refine splitGap ?_ step443468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443469⟩, True.intro⟩, True.intro⟩, step443470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397874 : Forces 13 101 14 [3,1,12,0,5,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step429792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429793⟩, True.intro⟩, True.intro⟩, step429794⟩, True.intro⟩, step429795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338115 : Forces 13 101 13 [3,1,12,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step397874
  decide +kernel

theorem step338116 : Forces 13 101 13 [3,1,0,12,5,6,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338117 : Forces 13 101 13 [3,1,0,0,5,6,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338118 : Forces 13 101 13 [3,1,0,0,5,6,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242406 : Forces 13 101 12 [3,1,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step338114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338115⟩, step338116⟩, True.intro⟩, True.intro⟩, step338117⟩, True.intro⟩, step338118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158680 : Forces 13 101 11 [3,1,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step242406
  decide +kernel

theorem step94408 : Forces 13 101 10 [3,1,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158680
  decide +kernel

theorem step46024 : Forces 13 101 9 [3,1,0,0,5,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94404⟩, step94405⟩, True.intro⟩, True.intro⟩, step94406⟩, True.intro⟩, step94407⟩, step94408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20247 : Forces 13 101 8 [3,1,0,0,5,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46019⟩, step46020⟩, True.intro⟩, True.intro⟩, step46021⟩, True.intro⟩, step46022⟩, step46023⟩, step46024⟩, True.intro⟩
  decide +kernel

theorem step46025 : Forces 13 101 9 [3,1,0,0,5,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46026 : Forces 13 101 9 [3,1,8,0,5,6,0,0,7,0,0,2] [] Required := by
  refine priced 9999 [(355,p 0x659314932a94730939468c41862083102),(59,p 0x659314932a94730939468c41862082902),(355,p 0x65931492e990730739468c41862082902),(474,p 0x32b94a4933c73982108),(710,p 0xc94a5113c73982108),(473,p 0x64a52889e39cc)] ?_
  decide +kernel

theorem step46027 : Forces 13 101 9 [3,1,0,8,5,6,0,0,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step94409 : Forces 13 101 10 [3,1,0,0,5,6,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94410 : Forces 13 101 10 [3,1,9,0,5,6,8,0,7,0,0,2] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step94411 : Forces 13 101 10 [3,1,0,9,5,6,8,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step94412 : Forces 13 101 10 [3,1,0,0,5,6,8,9,7,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314918a40f2c518828c2),(834,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94413 : Forces 13 101 10 [3,1,0,0,5,6,8,0,7,9,0,2] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316932520e250612828f34618830c2),(769,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step94414 : Forces 13 101 10 [3,1,0,0,5,6,8,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46028 : Forces 13 101 9 [3,1,0,0,5,6,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step94409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94410⟩, step94411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94412⟩, True.intro⟩, step94413⟩, step94414⟩, True.intro⟩
  decide +kernel

theorem step46029 : Forces 13 101 9 [3,1,0,0,5,6,0,8,7,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314918a41528e612728f34618828c2),(286,p 0x659314918a41524e612728d34618828c2),(286,p 0x3252941ce70e18c4),(571,p 0x325294)] ?_
  decide +kernel

theorem step94415 : Forces 13 101 10 [3,1,0,0,5,6,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94416 : Forces 13 101 10 [3,1,9,0,5,6,0,0,7,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94417 : Forces 13 101 10 [3,1,0,9,5,6,0,0,7,8,0,2] [] Required := by
  refine priced 9998 [(417,p 0x3262d4316932a94730939441c834618830c2),(416,p 0x3262d431692ea92730839439c834618830c2),(417,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94418 : Forces 13 101 10 [3,1,0,0,5,6,9,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94419 : Forces 13 101 10 [3,1,0,0,5,6,0,9,7,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94420 : Forces 13 101 10 [3,1,0,0,5,6,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46030 : Forces 13 101 9 [3,1,0,0,5,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step94415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94416⟩, step94417⟩, True.intro⟩, True.intro⟩, step94418⟩, step94419⟩, True.intro⟩, True.intro⟩, step94420⟩, True.intro⟩
  decide +kernel

theorem step94421 : Forces 13 101 10 [3,1,0,0,5,6,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94422 : Forces 13 101 10 [3,1,9,0,5,6,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94423 : Forces 13 101 10 [3,1,0,9,5,6,0,0,7,0,8,2] [] Required := by
  refine priced 10005 [(435,p 0x19314932a92730939439c834618830c2),(435,p 0x19314932a92730839439c834618828c2),(869,p 0xa52839ce)] ?_
  decide +kernel

theorem step338119 : Forces 13 101 13 [3,1,0,0,5,6,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step338120 : Forces 13 101 13 [3,1,12,0,5,6,9,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step338121 : Forces 13 101 13 [3,1,0,12,5,6,9,0,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c524c9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step397875 : Forces 13 101 14 [3,1,0,0,5,6,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step397876 : Forces 13 101 14 [3,1,13,0,5,6,9,12,7,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step397877 : Forces 13 101 14 [3,1,0,13,5,6,9,12,7,0,8,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step397878 : Forces 13 101 14 [3,1,0,0,5,6,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step338122 : Forces 13 101 13 [3,1,0,0,5,6,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step397875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397876⟩, step397877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338123 : Forces 13 101 13 [3,1,0,0,5,6,9,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step242407 : Forces 13 101 12 [3,1,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step338119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338120⟩, step338121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338122⟩, True.intro⟩, step338123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158681 : Forces 13 101 11 [3,1,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step242407
  decide +kernel

theorem step94424 : Forces 13 101 10 [3,1,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158681
  decide +kernel

theorem step338124 : Forces 13 101 13 [3,1,0,0,5,6,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step338125 : Forces 13 101 13 [3,1,12,0,5,6,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338126 : Forces 13 101 13 [3,1,0,12,5,6,0,9,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step397879 : Forces 13 101 14 [3,1,0,0,5,6,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step397880 : Forces 13 101 14 [3,1,13,0,5,6,12,9,7,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step397881 : Forces 13 101 14 [3,1,0,13,5,6,12,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step397882 : Forces 13 101 14 [3,1,0,0,5,6,12,9,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step338127 : Forces 13 101 13 [3,1,0,0,5,6,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step397879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397880⟩, step397881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397883 : Forces 13 101 14 [3,1,0,0,5,6,0,9,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443471 : Forces 13 101 16 [3,1,13,0,5,6,0,9,7,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443472 : Forces 13 101 16 [3,1,13,15,5,6,0,9,7,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step450864 : Forces 13 101 19 [3,1,13,0,5,6,15,9,7,12,8,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450865 : Forces 13 101 19 [3,1,13,18,5,6,15,9,7,12,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step450452 : Forces 13 101 18 [3,1,13,0,5,6,15,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step450864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448955 : Forces 13 101 17 [3,1,13,0,5,6,15,9,7,12,8,2] [] Required := by
  refine advance 0 3 ?_ step450452
  decide +kernel

theorem step443473 : Forces 13 101 16 [3,1,13,0,5,6,15,9,7,12,8,2] [] Required := by
  refine advance 7 9 ?_ step448955
  decide +kernel

theorem step429796 : Forces 13 101 15 [3,1,13,0,5,6,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step443471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443472⟩, True.intro⟩, True.intro⟩, step443473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397884 : Forces 13 101 14 [3,1,13,0,5,6,0,9,7,12,8,2] [] Required := by
  refine advance 1 3 ?_ step429796
  decide +kernel

theorem step397885 : Forces 13 101 14 [3,1,0,13,5,6,0,9,7,12,8,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step397886 : Forces 13 101 14 [3,1,0,0,5,6,13,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step338128 : Forces 13 101 13 [3,1,0,0,5,6,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step397883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397884⟩, step397885⟩, True.intro⟩, True.intro⟩, step397886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242408 : Forces 13 101 12 [3,1,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step338124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338125⟩, step338126⟩, True.intro⟩, True.intro⟩, step338127⟩, True.intro⟩, True.intro⟩, step338128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158682 : Forces 13 101 11 [3,1,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step242408
  decide +kernel

theorem step94425 : Forces 13 101 10 [3,1,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158682
  decide +kernel

theorem step94426 : Forces 13 101 10 [3,1,0,0,5,6,0,0,7,9,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46031 : Forces 13 101 9 [3,1,0,0,5,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94422⟩, step94423⟩, True.intro⟩, True.intro⟩, step94424⟩, step94425⟩, True.intro⟩, step94426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20248 : Forces 13 101 8 [3,1,0,0,5,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46026⟩, step46027⟩, True.intro⟩, True.intro⟩, step46028⟩, step46029⟩, True.intro⟩, step46030⟩, step46031⟩, True.intro⟩
  decide +kernel

theorem step46032 : Forces 13 101 9 [3,1,0,0,5,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46033 : Forces 13 101 9 [3,1,8,0,5,6,0,0,0,7,0,2] [] Required := by
  refine priced 10004 [(698,p 0x64c5a8cb2a92730839478c41862083102),(930,p 0x3262d45513c73982108),(349,p 0x316b2689e39cc),(116,p 0x9a239ce),(349,p 0x2239ce)] ?_
  decide +kernel

theorem step46034 : Forces 13 101 9 [3,1,0,8,5,6,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step46035 : Forces 13 101 9 [3,1,0,0,5,6,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94427 : Forces 13 101 10 [3,1,0,0,5,6,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94428 : Forces 13 101 10 [3,1,9,0,5,6,0,8,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0x19316a2a4a504473982108),(714,p 0xb5ac39ce),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step94429 : Forces 13 101 10 [3,1,0,9,5,6,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94430 : Forces 13 101 10 [3,1,0,0,5,6,9,8,0,7,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94431 : Forces 13 101 10 [3,1,0,0,5,6,0,8,9,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94432 : Forces 13 101 10 [3,1,0,0,5,6,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46036 : Forces 13 101 9 [3,1,0,0,5,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94428⟩, step94429⟩, True.intro⟩, True.intro⟩, step94430⟩, True.intro⟩, step94431⟩, True.intro⟩, step94432⟩, True.intro⟩
  decide +kernel

theorem step94433 : Forces 13 101 10 [3,1,0,0,5,6,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94434 : Forces 13 101 10 [3,1,9,0,5,6,0,0,8,7,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94435 : Forces 13 101 10 [3,1,0,9,5,6,0,0,8,7,0,2] [] Required := by
  refine priced 9998 [(417,p 0x3262d4316932a94730939441c834618830c2),(416,p 0x3262d431692ea92730839439c834618830c2),(417,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94436 : Forces 13 101 10 [3,1,0,0,5,6,9,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94437 : Forces 13 101 10 [3,1,0,0,5,6,0,9,8,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94438 : Forces 13 101 10 [3,1,0,0,5,6,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46037 : Forces 13 101 9 [3,1,0,0,5,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94434⟩, step94435⟩, True.intro⟩, True.intro⟩, step94436⟩, step94437⟩, True.intro⟩, True.intro⟩, step94438⟩, True.intro⟩
  decide +kernel

theorem step94439 : Forces 13 101 10 [3,1,0,0,5,6,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step94440 : Forces 13 101 10 [3,1,9,0,5,6,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94441 : Forces 13 101 10 [3,1,0,9,5,6,0,0,0,7,8,2] [] Required := by
  refine priced 40 [(3,p 0xcb2a92730839441c834618830c2),(2,p 0x1544f1ce60e18c4),(1,p 0x2a89e39cc),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step94442 : Forces 13 101 10 [3,1,0,0,5,6,9,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step338129 : Forces 13 101 13 [3,1,0,0,5,6,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step338130 : Forces 13 101 13 [3,1,12,0,5,6,0,9,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step338131 : Forces 13 101 13 [3,1,0,12,5,6,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338132 : Forces 13 101 13 [3,1,0,0,5,6,12,9,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step397887 : Forces 13 101 14 [3,1,0,0,5,6,0,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step397888 : Forces 13 101 14 [3,1,13,0,5,6,0,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429797 : Forces 13 101 15 [3,1,0,13,5,6,0,9,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429798 : Forces 13 101 15 [3,1,14,13,5,6,0,9,12,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429799 : Forces 13 101 15 [3,1,0,13,5,6,14,9,12,7,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397889 : Forces 13 101 14 [3,1,0,13,5,6,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step429797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397890 : Forces 13 101 14 [3,1,0,0,5,6,13,9,12,7,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step338133 : Forces 13 101 13 [3,1,0,0,5,6,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step397887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397888⟩, step397889⟩, True.intro⟩, True.intro⟩, step397890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242409 : Forces 13 101 12 [3,1,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step338129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338130⟩, step338131⟩, True.intro⟩, True.intro⟩, step338132⟩, True.intro⟩, step338133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158683 : Forces 13 101 11 [3,1,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step242409
  decide +kernel

theorem step94443 : Forces 13 101 10 [3,1,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158683
  decide +kernel

theorem step94444 : Forces 13 101 10 [3,1,0,0,5,6,0,0,9,7,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46038 : Forces 13 101 9 [3,1,0,0,5,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94440⟩, step94441⟩, True.intro⟩, True.intro⟩, step94442⟩, step94443⟩, step94444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20249 : Forces 13 101 8 [3,1,0,0,5,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46033⟩, step46034⟩, True.intro⟩, True.intro⟩, step46035⟩, step46036⟩, step46037⟩, True.intro⟩, step46038⟩, True.intro⟩
  decide +kernel

end Pure13L101
