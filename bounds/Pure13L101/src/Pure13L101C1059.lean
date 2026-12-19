import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34564 : Forces 13 101 9 [1,0,3,0,7,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step133288 : Forces 13 101 11 [1,8,3,0,7,0,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step133289 : Forces 13 101 11 [1,8,3,10,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step133290 : Forces 13 101 11 [1,8,3,0,7,10,5,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step376307 : Forces 13 101 14 [1,8,3,0,7,0,5,10,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376308 : Forces 13 101 14 [1,8,3,13,7,0,5,10,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step417724 : Forces 13 101 15 [1,8,3,0,7,13,5,10,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417725 : Forces 13 101 15 [1,8,3,14,7,13,5,10,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step446546 : Forces 13 101 17 [1,8,3,0,7,13,5,10,14,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446547 : Forces 13 101 17 [1,8,3,16,7,13,5,10,14,0,4,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step446548 : Forces 13 101 17 [1,8,3,0,7,13,5,10,14,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438338 : Forces 13 101 16 [1,8,3,0,7,13,5,10,14,0,4,2] [] Required := by
  refine splitGap ?_ step446546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417726 : Forces 13 101 15 [1,8,3,0,7,13,5,10,14,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438338
  decide +kernel

theorem step417727 : Forces 13 101 15 [1,8,3,0,7,13,5,10,0,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376309 : Forces 13 101 14 [1,8,3,0,7,13,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step417724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417726⟩, step417727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417728 : Forces 13 101 15 [1,8,3,0,7,0,5,10,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417729 : Forces 13 101 15 [1,8,3,14,7,0,5,10,13,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step446549 : Forces 13 101 17 [1,8,3,0,7,14,5,10,13,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446550 : Forces 13 101 17 [1,8,3,16,7,14,5,10,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step446551 : Forces 13 101 17 [1,8,3,0,7,14,5,10,13,16,4,2] [] Required := by
  refine collision 5 8 8 10 29 ?_
  decide +kernel

theorem step438339 : Forces 13 101 16 [1,8,3,0,7,14,5,10,13,0,4,2] [] Required := by
  refine splitGap ?_ step446549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417730 : Forces 13 101 15 [1,8,3,0,7,14,5,10,13,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438339
  decide +kernel

theorem step446552 : Forces 13 101 17 [1,8,3,0,7,0,5,10,13,14,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446553 : Forces 13 101 17 [1,8,3,16,7,0,5,10,13,14,4,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step446554 : Forces 13 101 17 [1,8,3,0,7,16,5,10,13,14,4,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step438340 : Forces 13 101 16 [1,8,3,0,7,0,5,10,13,14,4,2] [] Required := by
  refine splitGap ?_ step446552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446553⟩, True.intro⟩, step446554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417731 : Forces 13 101 15 [1,8,3,0,7,0,5,10,13,14,4,2] [] Required := by
  refine advance 6 8 ?_ step438340
  decide +kernel

theorem step376310 : Forces 13 101 14 [1,8,3,0,7,0,5,10,13,0,4,2] [] Required := by
  refine splitGap ?_ step417728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417729⟩, True.intro⟩, step417730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376311 : Forces 13 101 14 [1,8,3,0,7,0,5,10,0,13,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a521cc6122106)] ?_
  decide +kernel

theorem step301626 : Forces 13 101 13 [1,8,3,0,7,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step376307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376308⟩, True.intro⟩, step376309⟩, True.intro⟩, True.intro⟩, step376310⟩, step376311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209444 : Forces 13 101 12 [1,8,3,0,7,0,5,10,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301626
  decide +kernel

theorem step133291 : Forces 13 101 11 [1,8,3,0,7,0,5,10,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209444
  decide +kernel

theorem step376312 : Forces 13 101 14 [1,8,3,0,7,0,5,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step376313 : Forces 13 101 14 [1,8,3,13,7,0,5,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step417732 : Forces 13 101 15 [1,8,3,0,7,13,5,0,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417733 : Forces 13 101 15 [1,8,3,14,7,13,5,0,10,0,4,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step438341 : Forces 13 101 16 [1,8,3,0,7,13,5,14,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438342 : Forces 13 101 16 [1,8,3,15,7,13,5,14,10,0,4,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step438343 : Forces 13 101 16 [1,8,3,0,7,13,5,14,10,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step417734 : Forces 13 101 15 [1,8,3,0,7,13,5,14,10,0,4,2] [] Required := by
  refine splitGap ?_ step438341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417735 : Forces 13 101 15 [1,8,3,0,7,13,5,0,10,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376314 : Forces 13 101 14 [1,8,3,0,7,13,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step417732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417734⟩, True.intro⟩, step417735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417736 : Forces 13 101 15 [1,8,3,0,7,0,5,13,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417737 : Forces 13 101 15 [1,8,3,14,7,0,5,13,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x19314922398a)] ?_
  decide +kernel

theorem step438344 : Forces 13 101 16 [1,8,3,0,7,14,5,13,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438345 : Forces 13 101 16 [1,8,3,15,7,14,5,13,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438346 : Forces 13 101 16 [1,8,3,0,7,14,5,13,10,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417738 : Forces 13 101 15 [1,8,3,0,7,14,5,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step438344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417739 : Forces 13 101 15 [1,8,3,0,7,0,5,13,10,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376315 : Forces 13 101 14 [1,8,3,0,7,0,5,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step417736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417737⟩, True.intro⟩, step417738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376316 : Forces 13 101 14 [1,8,3,0,7,0,5,0,10,13,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step301627 : Forces 13 101 13 [1,8,3,0,7,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step376312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376313⟩, True.intro⟩, step376314⟩, True.intro⟩, step376315⟩, True.intro⟩, step376316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209445 : Forces 13 101 12 [1,8,3,0,7,0,5,0,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301627
  decide +kernel

theorem step133292 : Forces 13 101 11 [1,8,3,0,7,0,5,0,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209445
  decide +kernel

theorem step133293 : Forces 13 101 11 [1,8,3,0,7,0,5,0,0,10,4,2] [] Required := by
  refine priced 10000 [(1333,p 0xca6420e3c731458841842082102),(667,p 0x9a2420e3c63142108),(2000,p 0x2689083863182108),(667,p 0x99084063182108)] ?_
  decide +kernel

theorem step73777 : Forces 13 101 10 [1,8,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step133288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133289⟩, True.intro⟩, step133290⟩, True.intro⟩, step133291⟩, step133292⟩, step133293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34565 : Forces 13 101 9 [1,8,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73777
  decide +kernel

theorem step34566 : Forces 13 101 9 [1,0,3,8,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step73778 : Forces 13 101 10 [1,0,3,0,7,8,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73779 : Forces 13 101 10 [1,9,3,0,7,8,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step73780 : Forces 13 101 10 [1,0,3,9,7,8,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step73781 : Forces 13 101 10 [1,0,3,0,7,8,5,9,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133294 : Forces 13 101 11 [1,0,3,0,7,8,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133295 : Forces 13 101 11 [1,10,3,0,7,8,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133296 : Forces 13 101 11 [1,0,3,10,7,8,5,0,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step133297 : Forces 13 101 11 [1,0,3,0,7,8,5,10,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133298 : Forces 13 101 11 [1,0,3,0,7,8,5,0,9,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x13250710830d18830e1882),(1,p 0x13250710830b14830e1882),(1,p 0x990838b14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step73782 : Forces 13 101 10 [1,0,3,0,7,8,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step133294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133295⟩, True.intro⟩, step133296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133297⟩, True.intro⟩, step133298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73783 : Forces 13 101 10 [1,0,3,0,7,8,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34567 : Forces 13 101 9 [1,0,3,0,7,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73779⟩, True.intro⟩, step73780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73781⟩, step73782⟩, step73783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73784 : Forces 13 101 10 [1,0,3,0,7,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step73785 : Forces 13 101 10 [1,9,3,0,7,0,5,8,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step73786 : Forces 13 101 10 [1,0,3,9,7,0,5,8,0,0,4,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step73787 : Forces 13 101 10 [1,0,3,0,7,9,5,8,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133299 : Forces 13 101 11 [1,0,3,0,7,0,5,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133300 : Forces 13 101 11 [1,10,3,0,7,0,5,8,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step133301 : Forces 13 101 11 [1,0,3,10,7,0,5,8,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133302 : Forces 13 101 11 [1,0,3,0,7,10,5,8,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step133303 : Forces 13 101 11 [1,0,3,0,7,0,5,8,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73788 : Forces 13 101 10 [1,0,3,0,7,0,5,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step133299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133300⟩, True.intro⟩, step133301⟩, True.intro⟩, step133302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73789 : Forces 13 101 10 [1,0,3,0,7,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step34568 : Forces 13 101 9 [1,0,3,0,7,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73785⟩, True.intro⟩, step73786⟩, True.intro⟩, step73787⟩, True.intro⟩, True.intro⟩, step73788⟩, step73789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73790 : Forces 13 101 10 [1,0,3,0,7,0,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209446 : Forces 13 101 12 [1,9,3,0,7,0,5,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209447 : Forces 13 101 12 [1,9,3,11,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417740 : Forces 13 101 15 [1,9,3,0,7,11,5,0,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417741 : Forces 13 101 15 [1,9,3,14,7,11,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438347 : Forces 13 101 16 [1,9,3,0,7,11,5,14,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438348 : Forces 13 101 16 [1,9,3,15,7,11,5,14,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step438349 : Forces 13 101 16 [1,9,3,0,7,11,5,14,8,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step417742 : Forces 13 101 15 [1,9,3,0,7,11,5,14,8,0,4,2] [] Required := by
  refine splitGap ?_ step438347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417743 : Forces 13 101 15 [1,9,3,0,7,11,5,0,8,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376317 : Forces 13 101 14 [1,9,3,0,7,11,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step417740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417742⟩, True.intro⟩, step417743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301628 : Forces 13 101 13 [1,9,3,0,7,11,5,0,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376317
  decide +kernel

theorem step209448 : Forces 13 101 12 [1,9,3,0,7,11,5,0,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301628
  decide +kernel

theorem step417744 : Forces 13 101 15 [1,9,3,0,7,0,5,11,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417745 : Forces 13 101 15 [1,9,3,14,7,0,5,11,8,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step417746 : Forces 13 101 15 [1,9,3,0,7,14,5,11,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step438350 : Forces 13 101 16 [1,9,3,0,7,0,5,11,8,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438351 : Forces 13 101 16 [1,9,3,15,7,0,5,11,8,14,4,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step438352 : Forces 13 101 16 [1,9,3,0,7,15,5,11,8,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step417747 : Forces 13 101 15 [1,9,3,0,7,0,5,11,8,14,4,2] [] Required := by
  refine splitGap ?_ step438350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438351⟩, True.intro⟩, step438352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376318 : Forces 13 101 14 [1,9,3,0,7,0,5,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step417744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417745⟩, True.intro⟩, step417746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301629 : Forces 13 101 13 [1,9,3,0,7,0,5,11,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376318
  decide +kernel

theorem step209449 : Forces 13 101 12 [1,9,3,0,7,0,5,11,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301629
  decide +kernel

theorem step209450 : Forces 13 101 12 [1,9,3,0,7,0,5,0,8,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step133304 : Forces 13 101 11 [1,9,3,0,7,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step209446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209447⟩, True.intro⟩, step209448⟩, True.intro⟩, step209449⟩, True.intro⟩, step209450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73791 : Forces 13 101 10 [1,9,3,0,7,0,5,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133304
  decide +kernel

theorem step73792 : Forces 13 101 10 [1,0,3,9,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133305 : Forces 13 101 11 [1,0,3,0,7,9,5,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133306 : Forces 13 101 11 [1,10,3,0,7,9,5,0,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133307 : Forces 13 101 11 [1,0,3,10,7,9,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209451 : Forces 13 101 12 [1,0,3,0,7,9,5,10,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209452 : Forces 13 101 12 [1,11,3,0,7,9,5,10,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step209453 : Forces 13 101 12 [1,0,3,11,7,9,5,10,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step209454 : Forces 13 101 12 [1,0,3,0,7,9,5,10,8,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step133308 : Forces 13 101 11 [1,0,3,0,7,9,5,10,8,0,4,2] [] Required := by
  refine splitGap ?_ step209451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209452⟩, True.intro⟩, step209453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133309 : Forces 13 101 11 [1,0,3,0,7,9,5,0,8,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73793 : Forces 13 101 10 [1,0,3,0,7,9,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133306⟩, True.intro⟩, step133307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133308⟩, True.intro⟩, step133309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133310 : Forces 13 101 11 [1,0,3,0,7,0,5,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step133311 : Forces 13 101 11 [1,10,3,0,7,0,5,9,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133312 : Forces 13 101 11 [1,0,3,10,7,0,5,9,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step133313 : Forces 13 101 11 [1,0,3,0,7,10,5,9,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step133314 : Forces 13 101 11 [1,0,3,0,7,0,5,9,8,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step73794 : Forces 13 101 10 [1,0,3,0,7,0,5,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133311⟩, True.intro⟩, step133312⟩, True.intro⟩, step133313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73795 : Forces 13 101 10 [1,0,3,0,7,0,5,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34569 : Forces 13 101 9 [1,0,3,0,7,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73791⟩, True.intro⟩, step73792⟩, True.intro⟩, step73793⟩, True.intro⟩, step73794⟩, True.intro⟩, step73795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73796 : Forces 13 101 10 [1,0,3,0,7,0,5,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73797 : Forces 13 101 10 [1,9,3,0,7,0,5,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73798 : Forces 13 101 10 [1,0,3,9,7,0,5,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73799 : Forces 13 101 10 [1,0,3,0,7,9,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step73800 : Forces 13 101 10 [1,0,3,0,7,0,5,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step73801 : Forces 13 101 10 [1,0,3,0,7,0,5,0,9,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34570 : Forces 13 101 9 [1,0,3,0,7,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step73796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73797⟩, True.intro⟩, step73798⟩, True.intro⟩, step73799⟩, True.intro⟩, step73800⟩, step73801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15439 : Forces 13 101 8 [1,0,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34565⟩, True.intro⟩, step34566⟩, True.intro⟩, step34567⟩, True.intro⟩, step34568⟩, step34569⟩, step34570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34571 : Forces 13 101 9 [1,0,3,0,0,7,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step34572 : Forces 13 101 9 [1,8,3,0,0,7,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step73802 : Forces 13 101 10 [1,0,3,8,0,7,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step73803 : Forces 13 101 10 [1,9,3,8,0,7,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73804 : Forces 13 101 10 [1,0,3,8,9,7,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step133315 : Forces 13 101 11 [1,0,3,8,0,7,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133316 : Forces 13 101 11 [1,10,3,8,0,7,5,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133317 : Forces 13 101 11 [1,0,3,8,10,7,5,9,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step133318 : Forces 13 101 11 [1,0,3,8,0,7,5,9,10,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133319 : Forces 13 101 11 [1,0,3,8,0,7,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step73805 : Forces 13 101 10 [1,0,3,8,0,7,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step133315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133316⟩, True.intro⟩, True.intro⟩, step133317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133318⟩, step133319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73806 : Forces 13 101 10 [1,0,3,8,0,7,5,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step73807 : Forces 13 101 10 [1,0,3,8,0,7,5,0,0,9,4,2] [] Required := by
  refine priced 10000 [(441,p 0xcb2520e25062239481ca3122082),(441,p 0xca64a0e21061e314818a3122082),(294,p 0xca64a0e21061e314814a3122082),(736,p 0x9a2420e14a50e1882)] ?_
  decide +kernel

theorem step34573 : Forces 13 101 9 [1,0,3,8,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73803⟩, True.intro⟩, True.intro⟩, step73804⟩, True.intro⟩, True.intro⟩, step73805⟩, step73806⟩, step73807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73808 : Forces 13 101 10 [1,0,3,0,8,7,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73809 : Forces 13 101 10 [1,9,3,0,8,7,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73810 : Forces 13 101 10 [1,0,3,9,8,7,5,0,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73811 : Forces 13 101 10 [1,0,3,0,8,7,5,9,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133320 : Forces 13 101 11 [1,0,3,0,8,7,5,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step446555 : Forces 13 101 17 [1,10,3,0,8,7,5,0,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step446556 : Forces 13 101 17 [1,10,3,16,8,7,5,0,9,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step449860 : Forces 13 101 18 [1,10,3,0,8,7,5,16,9,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449861 : Forces 13 101 18 [1,10,3,17,8,7,5,16,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step449862 : Forces 13 101 18 [1,10,3,0,8,7,5,16,9,17,4,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step446557 : Forces 13 101 17 [1,10,3,0,8,7,5,16,9,0,4,2] [] Required := by
  refine splitGap ?_ step449860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446558 : Forces 13 101 17 [1,10,3,0,8,7,5,0,9,16,4,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step438353 : Forces 13 101 16 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step446555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446557⟩, True.intro⟩, step446558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417748 : Forces 13 101 15 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438353
  decide +kernel

theorem step376319 : Forces 13 101 14 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417748
  decide +kernel

theorem step301630 : Forces 13 101 13 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376319
  decide +kernel

theorem step209455 : Forces 13 101 12 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step301630
  decide +kernel

theorem step133321 : Forces 13 101 11 [1,10,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209455
  decide +kernel

theorem step133322 : Forces 13 101 11 [1,0,3,10,8,7,5,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133323 : Forces 13 101 11 [1,0,3,0,8,7,5,10,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133324 : Forces 13 101 11 [1,0,3,0,8,7,5,0,9,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x13250710830d18830e1882),(1,p 0x13250710830b14830e1882),(1,p 0x990838b14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step73812 : Forces 13 101 10 [1,0,3,0,8,7,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step133320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133321⟩, True.intro⟩, step133322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133323⟩, True.intro⟩, step133324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73813 : Forces 13 101 10 [1,0,3,0,8,7,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34574 : Forces 13 101 9 [1,0,3,0,8,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73809⟩, True.intro⟩, step73810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73811⟩, step73812⟩, step73813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73814 : Forces 13 101 10 [1,0,3,0,0,7,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73815 : Forces 13 101 10 [1,9,3,0,0,7,5,8,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step73816 : Forces 13 101 10 [1,0,3,9,0,7,5,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73817 : Forces 13 101 10 [1,0,3,0,9,7,5,8,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step73818 : Forces 13 101 10 [1,0,3,0,0,7,5,8,9,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x19314918a40c51c628c4d120831a3082),(357,p 0x64c52452903cb1483122082),(1072,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step73819 : Forces 13 101 10 [1,0,3,0,0,7,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step34575 : Forces 13 101 9 [1,0,3,0,0,7,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73815⟩, True.intro⟩, step73816⟩, step73817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73818⟩, step73819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73820 : Forces 13 101 10 [1,0,3,0,0,7,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73821 : Forces 13 101 10 [1,9,3,0,0,7,5,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73822 : Forces 13 101 10 [1,0,3,9,0,7,5,0,8,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step133325 : Forces 13 101 11 [1,0,3,0,9,7,5,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438354 : Forces 13 101 16 [1,10,3,0,9,7,5,0,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438355 : Forces 13 101 16 [1,10,3,15,9,7,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step449863 : Forces 13 101 18 [1,10,3,0,9,7,5,15,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449864 : Forces 13 101 18 [1,10,3,17,9,7,5,15,8,0,4,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step449865 : Forces 13 101 18 [1,10,3,0,9,7,5,15,8,17,4,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step446559 : Forces 13 101 17 [1,10,3,0,9,7,5,15,8,0,4,2] [] Required := by
  refine splitGap ?_ step449863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438356 : Forces 13 101 16 [1,10,3,0,9,7,5,15,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446559
  decide +kernel

theorem step438357 : Forces 13 101 16 [1,10,3,0,9,7,5,0,8,15,4,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step417749 : Forces 13 101 15 [1,10,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step438354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438356⟩, True.intro⟩, step438357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376320 : Forces 13 101 14 [1,10,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417749
  decide +kernel

theorem step301631 : Forces 13 101 13 [1,10,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376320
  decide +kernel

theorem step209456 : Forces 13 101 12 [1,10,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine advance 5 7 ?_ step301631
  decide +kernel

theorem step133326 : Forces 13 101 11 [1,10,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209456
  decide +kernel

theorem step133327 : Forces 13 101 11 [1,0,3,10,9,7,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133328 : Forces 13 101 11 [1,0,3,0,9,7,5,10,8,0,4,2] [] Required := by
  refine priced 100 [(4,p 0xc98a48c520628e314614a29320831e3882),(12,p 0x18a50910830e1882),(1,p 0xe1882)] ?_
  decide +kernel

theorem step133329 : Forces 13 101 11 [1,0,3,0,9,7,5,0,8,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73823 : Forces 13 101 10 [1,0,3,0,9,7,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133326⟩, True.intro⟩, step133327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133328⟩, True.intro⟩, step133329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133330 : Forces 13 101 11 [1,0,3,0,0,7,5,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133331 : Forces 13 101 11 [1,10,3,0,0,7,5,9,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step133332 : Forces 13 101 11 [1,0,3,10,0,7,5,9,8,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133333 : Forces 13 101 11 [1,0,3,0,10,7,5,9,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step133334 : Forces 13 101 11 [1,0,3,0,0,7,5,9,8,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step73824 : Forces 13 101 10 [1,0,3,0,0,7,5,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133331⟩, True.intro⟩, step133332⟩, step133333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73825 : Forces 13 101 10 [1,0,3,0,0,7,5,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34576 : Forces 13 101 9 [1,0,3,0,0,7,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73821⟩, True.intro⟩, step73822⟩, step73823⟩, True.intro⟩, True.intro⟩, step73824⟩, True.intro⟩, step73825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34577 : Forces 13 101 9 [1,0,3,0,0,7,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step15440 : Forces 13 101 8 [1,0,3,0,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34572⟩, True.intro⟩, step34573⟩, step34574⟩, True.intro⟩, True.intro⟩, step34575⟩, step34576⟩, step34577⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
