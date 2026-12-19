import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29939 : Forces 13 101 9 [1,0,0,5,0,3,0,0,0,7,2,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step29940 : Forces 13 101 9 [1,8,0,5,0,3,0,0,0,7,2,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step29941 : Forces 13 101 9 [1,0,8,5,0,3,0,0,0,7,2,4] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step29942 : Forces 13 101 9 [1,0,0,5,8,3,0,0,0,7,2,4] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step29943 : Forces 13 101 9 [1,0,0,5,0,3,8,0,0,7,2,4] [] Required := by
  refine priced 9998 [(128,p 0x1964c41c5a0c44829079a3082),(1154,p 0x1954941c420c3c72905922082),(128,p 0x44841c48a1082),(769,p 0x21080a1082)] ?_
  decide +kernel

theorem step117461 : Forces 13 101 11 [1,0,0,5,0,3,0,8,0,7,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step275427 : Forces 13 101 13 [1,10,0,5,0,3,0,8,0,7,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275428 : Forces 13 101 13 [1,10,12,5,0,3,0,8,0,7,2,4] [] Required := by
  refine priced 10002 [(1111,p 0x192d282241cc3c62902946),(556,p 0x1725282241cc3c62902946),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step275429 : Forces 13 101 13 [1,10,0,5,12,3,0,8,0,7,2,4] [] Required := by
  refine priced 5000 [(128,p 0x64c4a0992730839439c834418820c2),(385,p 0x64b4a0890730839439c834418820c2),(128,p 0x64b4a0890730839439c82c418820c2),(128,p 0x25291e39cc)] ?_
  decide +kernel

theorem step410008 : Forces 13 101 15 [1,10,0,5,0,3,12,8,0,7,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445429 : Forces 13 101 17 [1,10,14,5,0,3,12,8,0,7,2,4] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step445430 : Forces 13 101 17 [1,10,14,5,16,3,12,8,0,7,2,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step445431 : Forces 13 101 17 [1,10,14,5,0,3,12,8,16,7,2,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step434813 : Forces 13 101 16 [1,10,14,5,0,3,12,8,0,7,2,4] [] Required := by
  refine splitGap ?_ step445429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410009 : Forces 13 101 15 [1,10,14,5,0,3,12,8,0,7,2,4] [] Required := by
  refine advance 5 7 ?_ step434813
  decide +kernel

theorem step410010 : Forces 13 101 15 [1,10,0,5,14,3,12,8,0,7,2,4] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step410011 : Forces 13 101 15 [1,10,0,5,0,3,12,8,14,7,2,4] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step361195 : Forces 13 101 14 [1,10,0,5,0,3,12,8,0,7,2,4] [] Required := by
  refine splitGap ?_ step410008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410009⟩, True.intro⟩, step410010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275430 : Forces 13 101 13 [1,10,0,5,0,3,12,8,0,7,2,4] [] Required := by
  refine advance 9 12 ?_ step361195
  decide +kernel

theorem step275431 : Forces 13 101 13 [1,10,0,5,0,3,0,8,12,7,2,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step187308 : Forces 13 101 12 [1,10,0,5,0,3,0,8,0,7,2,4] [] Required := by
  refine splitGap ?_ step275427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275428⟩, True.intro⟩, step275429⟩, True.intro⟩, step275430⟩, True.intro⟩, step275431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117462 : Forces 13 101 11 [1,10,0,5,0,3,0,8,0,7,2,4] [] Required := by
  refine advance 0 2 ?_ step187308
  decide +kernel

theorem step117463 : Forces 13 101 11 [1,0,10,5,0,3,0,8,0,7,2,4] [] Required := by
  refine priced 5000 [(96,p 0xc98941324e61e394818a3122082),(385,p 0xc96941120e61e394818a3122082),(192,p 0xc96941120e61e314814a3122082),(481,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step117464 : Forces 13 101 11 [1,0,0,5,10,3,0,8,0,7,2,4] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step117465 : Forces 13 101 11 [1,0,0,5,0,3,10,8,0,7,2,4] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step117466 : Forces 13 101 11 [1,0,0,5,0,3,0,8,10,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step63628 : Forces 13 101 10 [1,0,0,5,0,3,0,8,0,7,2,4] [] Required := by
  refine splitGap ?_ step117461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117462⟩, step117463⟩, True.intro⟩, step117464⟩, True.intro⟩, step117465⟩, True.intro⟩, step117466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29944 : Forces 13 101 9 [1,0,0,5,0,3,0,8,0,7,2,4] [] Required := by
  refine advance 9 11 ?_ step63628
  decide +kernel

theorem step29945 : Forces 13 101 9 [1,0,0,5,0,3,0,0,8,7,2,4] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4c829079a3082),(128,p 0xcae59cc44829069a3082),(45,p 0xcaa51cc44729069a3082),(21,p 0xca241cc4472906922082),(12,p 0xca241cc4462904922082),(145,p 0xca241cc3c62904922082),(762,p 0xaa241cc3c62904922082),(21,p 0xaa241cc3c629048e1882),(157,p 0xaa241cc3c629038e1882),(20,p 0x9a241cc3c629038e1882),(140,p 0x8a241cc3c629038e1882),(66,p 0x22890730629438e1882),(140,p 0x2278e730629438e1882)] ?_
  decide +kernel

theorem step13769 : Forces 13 101 8 [1,0,0,5,0,3,0,0,0,7,2,4] [] Required := by
  refine splitGap ?_ step29939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29940⟩, step29941⟩, True.intro⟩, step29942⟩, True.intro⟩, step29943⟩, step29944⟩, step29945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13770 : Forces 13 101 8 [1,0,0,0,5,3,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

theorem step13771 : Forces 13 101 8 [1,7,0,0,5,3,0,0,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step63629 : Forces 13 101 10 [1,0,7,0,5,3,0,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step63630 : Forces 13 101 10 [1,9,7,0,5,3,0,0,0,0,2,4] [] Required := by
  refine priced 9999 [(714,p 0x32cb2992730939478c41862083102),(715,p 0x194d13c73982108),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step63631 : Forces 13 101 10 [1,0,7,9,5,3,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step63632 : Forces 13 101 10 [1,0,7,0,5,3,9,0,0,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x32cb24a0e250612828f1c831a3082),(1,p 0x32ca64a0e210610828d18830e1882),(5,p 0x195d3210710830d10830e1882),(3,p 0x1321080a1082)] ?_
  decide +kernel

theorem step117467 : Forces 13 101 11 [1,0,7,0,5,3,0,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275432 : Forces 13 101 13 [1,10,7,0,5,3,0,9,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275433 : Forces 13 101 13 [1,10,7,12,5,3,0,9,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step275434 : Forces 13 101 13 [1,10,7,0,5,3,12,9,0,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xcb26250252712930949488e41862083102),(2223,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361196 : Forces 13 101 14 [1,10,7,0,5,3,0,9,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361197 : Forces 13 101 14 [1,10,7,13,5,3,0,9,12,0,2,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step361198 : Forces 13 101 14 [1,10,7,0,5,3,13,9,12,0,2,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step410012 : Forces 13 101 15 [1,10,7,0,5,3,0,9,12,13,2,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step410013 : Forces 13 101 15 [1,10,7,14,5,3,0,9,12,13,2,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step410014 : Forces 13 101 15 [1,10,7,0,5,3,14,9,12,13,2,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step361199 : Forces 13 101 14 [1,10,7,0,5,3,0,9,12,13,2,4] [] Required := by
  refine splitGap ?_ step410012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410013⟩, True.intro⟩, True.intro⟩, step410014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275435 : Forces 13 101 13 [1,10,7,0,5,3,0,9,12,0,2,4] [] Required := by
  refine splitGap ?_ step361196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361197⟩, True.intro⟩, True.intro⟩, step361198⟩, True.intro⟩, True.intro⟩, step361199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275436 : Forces 13 101 13 [1,10,7,0,5,3,0,9,0,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187309 : Forces 13 101 12 [1,10,7,0,5,3,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step275432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275433⟩, True.intro⟩, True.intro⟩, step275434⟩, True.intro⟩, step275435⟩, step275436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117468 : Forces 13 101 11 [1,10,7,0,5,3,0,9,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step187309
  decide +kernel

theorem step117469 : Forces 13 101 11 [1,0,7,10,5,3,0,9,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step117470 : Forces 13 101 11 [1,0,7,0,5,3,10,9,0,0,2,4] [] Required := by
  refine priced 9999 [(291,p 0x1964c4a0624e312616929320831e3882),(132,p 0x1964c4a0524e25261292911c831a3082),(1244,p 0xca64a5014840e1882),(105,p 0x25290a1082)] ?_
  decide +kernel

theorem step117471 : Forces 13 101 11 [1,0,7,0,5,3,0,9,10,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x19314918a41724e612728f18831a3082),(286,p 0x19314918a41324e612728f18831a3082),(142,p 0x19314918a41324e612728f1883162882),(572,p 0x19314916a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step117472 : Forces 13 101 11 [1,0,7,0,5,3,0,9,0,10,2,4] [] Required := by
  refine priced 10002 [(1667,p 0xc92941120e610728d18830e1882),(1666,p 0x25290a1082)] ?_
  decide +kernel

theorem step63633 : Forces 13 101 10 [1,0,7,0,5,3,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117468⟩, True.intro⟩, step117469⟩, True.intro⟩, True.intro⟩, step117470⟩, True.intro⟩, step117471⟩, step117472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63634 : Forces 13 101 10 [1,0,7,0,5,3,0,0,9,0,2,4] [] Required := by
  refine priced 10001 [(385,p 0x32629265324e612728f18831a3082),(128,p 0x32629265324e612728f1883162882),(897,p 0x3262924d120e60e728d10830e1882),(385,p 0x111ce70a1082),(384,p 0x21080a1082)] ?_
  decide +kernel

theorem step63635 : Forces 13 101 10 [1,0,7,0,5,3,0,0,0,9,2,4] [] Required := by
  refine priced 10 [(2,p 0x194d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step29946 : Forces 13 101 9 [1,0,7,0,5,3,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63630⟩, True.intro⟩, step63631⟩, True.intro⟩, True.intro⟩, step63632⟩, step63633⟩, step63634⟩, step63635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13772 : Forces 13 101 8 [1,0,7,0,5,3,0,0,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step29946
  decide +kernel

theorem step13773 : Forces 13 101 8 [1,0,0,7,5,3,0,0,0,0,2,4] [] Required := by
  refine priced 10002 [(203,p 0x65965324e610728839079a3082),(565,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(68,p 0x32ca678e730739448a1082),(237,p 0x329a278e730739438a1082),(68,p 0x194d13c739838a1082),(45,p 0x65321080a1082)] ?_
  decide +kernel

theorem step13774 : Forces 13 101 8 [1,0,0,0,5,3,7,0,0,0,2,4] [] Required := by
  refine priced 9999 [(222,p 0x6594c941c420c21051e6922082),(1111,p 0x6594c941c420c21051e58e1882),(667,p 0x194d321071638e1882),(667,p 0x94a438a1082)] ?_
  decide +kernel

theorem step63636 : Forces 13 101 10 [1,0,0,0,5,3,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step187310 : Forces 13 101 12 [1,9,0,0,5,3,0,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275437 : Forces 13 101 13 [1,9,11,0,5,3,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275438 : Forces 13 101 13 [1,9,11,12,5,3,0,7,0,0,2,4] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step275439 : Forces 13 101 13 [1,9,11,0,5,3,12,7,0,0,2,4] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step361200 : Forces 13 101 14 [1,9,11,0,5,3,0,7,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361201 : Forces 13 101 14 [1,9,11,13,5,3,0,7,12,0,2,4] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step361202 : Forces 13 101 14 [1,9,11,0,5,3,13,7,12,0,2,4] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step361203 : Forces 13 101 14 [1,9,11,0,5,3,0,7,12,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275440 : Forces 13 101 13 [1,9,11,0,5,3,0,7,12,0,2,4] [] Required := by
  refine splitGap ?_ step361200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361201⟩, True.intro⟩, True.intro⟩, step361202⟩, True.intro⟩, True.intro⟩, step361203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361204 : Forces 13 101 14 [1,9,11,0,5,3,0,7,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361205 : Forces 13 101 14 [1,9,11,13,5,3,0,7,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361206 : Forces 13 101 14 [1,9,11,0,5,3,13,7,0,12,2,4] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step361207 : Forces 13 101 14 [1,9,11,0,5,3,0,7,13,12,2,4] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step275441 : Forces 13 101 13 [1,9,11,0,5,3,0,7,0,12,2,4] [] Required := by
  refine splitGap ?_ step361204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361205⟩, True.intro⟩, True.intro⟩, step361206⟩, True.intro⟩, step361207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187311 : Forces 13 101 12 [1,9,11,0,5,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275438⟩, True.intro⟩, True.intro⟩, step275439⟩, True.intro⟩, step275440⟩, step275441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187312 : Forces 13 101 12 [1,9,0,11,5,3,0,7,0,0,2,4] [] Required := by
  refine priced 9999 [(556,p 0x1964c4a0a92730939441c834618830c2),(277,p 0x1964b4a0990730839439c834618830c2),(1111,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187313 : Forces 13 101 12 [1,9,0,0,5,3,11,7,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187314 : Forces 13 101 12 [1,9,0,0,5,3,0,7,11,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x19314918a41324e612728f34518828c2),(370,p 0x19314918a41320e610728d2c318818c2)] ?_
  decide +kernel

theorem step275442 : Forces 13 101 13 [1,9,0,0,5,3,0,7,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step410015 : Forces 13 101 15 [1,9,12,0,5,3,0,7,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step410016 : Forces 13 101 15 [1,9,12,14,5,3,0,7,0,11,2,4] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step410017 : Forces 13 101 15 [1,9,12,0,5,3,14,7,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410018 : Forces 13 101 15 [1,9,12,0,5,3,0,7,14,11,2,4] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step361208 : Forces 13 101 14 [1,9,12,0,5,3,0,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step410015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410016⟩, True.intro⟩, True.intro⟩, step410017⟩, True.intro⟩, step410018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275443 : Forces 13 101 13 [1,9,12,0,5,3,0,7,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361208
  decide +kernel

theorem step275444 : Forces 13 101 13 [1,9,0,12,5,3,0,7,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step275445 : Forces 13 101 13 [1,9,0,0,5,3,12,7,0,11,2,4] [] Required := by
  refine priced 10007 [(323,p 0x64c4a0624e2d2614929134518828c2),(2258,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step275446 : Forces 13 101 13 [1,9,0,0,5,3,0,7,12,11,2,4] [] Required := by
  refine priced 10002 [(476,p 0x1324e610728f34518828c2),(953,p 0x1120e610728d2c318818c2),(476,p 0x18c6)] ?_
  decide +kernel

theorem step187315 : Forces 13 101 12 [1,9,0,0,5,3,0,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step275442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275443⟩, step275444⟩, True.intro⟩, True.intro⟩, step275445⟩, True.intro⟩, step275446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117473 : Forces 13 101 11 [1,9,0,0,5,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step187310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187311⟩, step187312⟩, True.intro⟩, True.intro⟩, step187313⟩, True.intro⟩, step187314⟩, step187315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63637 : Forces 13 101 10 [1,9,0,0,5,3,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117473
  decide +kernel

theorem step117474 : Forces 13 101 11 [1,0,9,0,5,3,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275447 : Forces 13 101 13 [1,10,9,0,5,3,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275448 : Forces 13 101 13 [1,10,9,12,5,3,0,7,0,0,2,4] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step275449 : Forces 13 101 13 [1,10,9,0,5,3,12,7,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step275450 : Forces 13 101 13 [1,10,9,0,5,3,0,7,12,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361209 : Forces 13 101 14 [1,10,9,0,5,3,0,7,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361210 : Forces 13 101 14 [1,10,9,13,5,3,0,7,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361211 : Forces 13 101 14 [1,10,9,0,5,3,13,7,0,12,2,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step361212 : Forces 13 101 14 [1,10,9,0,5,3,0,7,13,12,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275451 : Forces 13 101 13 [1,10,9,0,5,3,0,7,0,12,2,4] [] Required := by
  refine splitGap ?_ step361209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361210⟩, True.intro⟩, True.intro⟩, step361211⟩, True.intro⟩, step361212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187316 : Forces 13 101 12 [1,10,9,0,5,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275448⟩, True.intro⟩, True.intro⟩, step275449⟩, True.intro⟩, step275450⟩, step275451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117475 : Forces 13 101 11 [1,10,9,0,5,3,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step187316
  decide +kernel

theorem step117476 : Forces 13 101 11 [1,0,9,10,5,3,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step117477 : Forces 13 101 11 [1,0,9,0,5,3,10,7,0,0,2,4] [] Required := by
  refine priced 9999 [(291,p 0x1964c4a0624e312616929320831e3882),(132,p 0x1964c4a0524e25261292911c831a3082),(1244,p 0xca64a5014840e1882),(105,p 0x25290a1082)] ?_
  decide +kernel

theorem step117478 : Forces 13 101 11 [1,0,9,0,5,3,0,7,10,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x19314918a41724e612728f18831a3082),(286,p 0x19314918a41324e612728f18831a3082),(142,p 0x19314918a41324e612728f1883162882),(572,p 0x19314916a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step117479 : Forces 13 101 11 [1,0,9,0,5,3,0,7,0,10,2,4] [] Required := by
  refine priced 10004 [(182,p 0xc98941524e61272911c831a3082),(909,p 0xc96941120e610728d18830e1882),(364,p 0xb92941120e610728d14830e1882)] ?_
  decide +kernel

theorem step63638 : Forces 13 101 10 [1,0,9,0,5,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117475⟩, True.intro⟩, step117476⟩, True.intro⟩, True.intro⟩, step117477⟩, True.intro⟩, step117478⟩, step117479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63639 : Forces 13 101 10 [1,0,0,9,5,3,0,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98941324e61272883906962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step63640 : Forces 13 101 10 [1,0,0,0,5,3,9,7,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step63641 : Forces 13 101 10 [1,0,0,0,5,3,0,7,9,0,2,4] [] Required := by
  refine priced 10000 [(559,p 0x32629231482a49cc24e51e69a3082),(210,p 0x32629231482649cc24e51a68e1882),(70,p 0x32629231482641cc20e51a68e1882),(210,p 0x32629231482641cc20e51a58e1882)] ?_
  decide +kernel

theorem step63642 : Forces 13 101 10 [1,0,0,0,5,3,0,7,0,9,2,4] [] Required := by
  refine priced 10002 [(238,p 0x1931282649cc20e51e6962882),(714,p 0x192d282241cc20e51a58e1882),(477,p 0x1725282241cc20e51a58e1882),(714,p 0x4a521ce71638a1082),(952,p 0x38a1082)] ?_
  decide +kernel

theorem step29947 : Forces 13 101 9 [1,0,0,0,5,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63637⟩, step63638⟩, step63639⟩, True.intro⟩, True.intro⟩, step63640⟩, True.intro⟩, step63641⟩, step63642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13775 : Forces 13 101 8 [1,0,0,0,5,3,0,7,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step29947
  decide +kernel

theorem step13776 : Forces 13 101 8 [1,0,0,0,5,3,0,0,7,0,2,4] [] Required := by
  refine priced 10004 [(417,p 0x64c524ca649cc24e51e69a3082),(139,p 0x64c524ca649cc24e51e6922082),(833,p 0x64c5249a241cc1ce51a48e1882),(278,p 0x44739c38a1082),(277,p 0x842038a1082),(278,p 0xa1082)] ?_
  decide +kernel

theorem step13777 : Forces 13 101 8 [1,0,0,0,5,3,0,0,0,7,2,4] [] Required := by
  refine priced 40 [(1,p 0x32ca641cc20e51e6962882),(3,p 0x32ba241cc20e51a58e1882),(2,p 0x2a8a239cc1ce51a48e1882),(6,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step6580 : Forces 13 101 7 [1,0,0,0,5,3,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13771⟩, step13772⟩, step13773⟩, True.intro⟩, True.intro⟩, step13774⟩, step13775⟩, step13776⟩, step13777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2655 : Forces 13 101 6 [1,0,0,0,5,3,0,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6580
  decide +kernel

theorem step13778 : Forces 13 101 8 [1,0,0,0,0,3,5,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

theorem step13779 : Forces 13 101 8 [1,7,0,0,0,3,5,0,0,0,2,4] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step13780 : Forces 13 101 8 [1,0,7,0,0,3,5,0,0,0,2,4] [] Required := by
  refine priced 10002 [(625,p 0x6594c941c4a0c44f1483122082),(313,p 0x6594c941c4a0c3cd1083122082),(312,p 0x6594c941c420c3cd1083122082),(313,p 0x6574c841c420c3c910830e1882),(312,p 0x65344841c420c3c910830e1882)] ?_
  decide +kernel

theorem step13781 : Forces 13 101 8 [1,0,0,7,0,3,5,0,0,0,2,4] [] Required := by
  refine priced 10000 [(75,p 0x65964c41c620c4c829089e3882),(978,p 0x6594c941c4a0c3c72904922082),(263,p 0x6574c941c420c3c72904922082),(263,p 0x194d1210710830629448e1882),(301,p 0xca6890838629438a1082)] ?_
  decide +kernel

theorem step13782 : Forces 13 101 8 [1,0,0,0,7,3,5,0,0,0,2,4] [] Required := by
  refine priced 9999 [(222,p 0x6594c941c420c21051e6922082),(1111,p 0x6594c941c420c21051e58e1882),(667,p 0x194d321071638e1882),(667,p 0x94a438a1082)] ?_
  decide +kernel

theorem step13783 : Forces 13 101 8 [1,0,0,0,0,3,5,7,0,0,2,4] [] Required := by
  refine priced 10002 [(34,p 0x659312818938c498ba679a3082),(444,p 0x659312818938c4989a679a3082),(34,p 0x659312818938c4989a24922082),(751,p 0x6494a469248e1882),(580,p 0x1238a1082)] ?_
  decide +kernel

theorem step13784 : Forces 13 101 8 [1,0,0,0,0,3,5,0,7,0,2,4] [] Required := by
  refine priced 10002 [(625,p 0x64c524992838941889e5922082),(208,p 0x64c524992838941889a4922082),(417,p 0x64c524992838841879a4922082),(417,p 0x64c524992838841879648e1882),(208,p 0x38a1082)] ?_
  decide +kernel

theorem step13785 : Forces 13 101 8 [1,0,0,0,0,3,5,0,0,7,2,4] [] Required := by
  refine priced 10006 [(221,p 0x32c98838c4189a279a3082),(367,p 0x32990838841879648e1882),(1250,p 0x2e890838841879248e1882),(74,p 0x26890838841869238a1082),(514,p 0x4c842069238a1082),(74,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step6581 : Forces 13 101 7 [1,0,0,0,0,3,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13779⟩, step13780⟩, step13781⟩, step13782⟩, True.intro⟩, True.intro⟩, step13783⟩, step13784⟩, step13785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2656 : Forces 13 101 6 [1,0,0,0,0,3,5,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6581
  decide +kernel

theorem step13786 : Forces 13 101 8 [1,0,0,0,0,3,0,5,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

end Pure13L101
