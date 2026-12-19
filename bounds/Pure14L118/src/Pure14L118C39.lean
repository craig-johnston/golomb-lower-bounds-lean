import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2488 : Forces 14 118 8 [1,4,0,0,0,2,0,0,0,0,0,6,3] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2489 : Forces 14 118 8 [1,4,7,0,0,2,0,0,0,0,0,6,3] [] Required := by
  refine priced 10004 [(278,p 0x1b6db5d528e62268c41862083102),(278,p 0x1b6db5d524e62268c41862083102),(555,p 0x1b5d54d120e61a48841842082102),(278,p 0x6d75534473986922106),(555,p 0x1755344f1ce61a2108),(556,p 0x1755344739c294a)] ?_
  decide +kernel

theorem step2490 : Forces 14 118 8 [1,4,0,7,0,2,0,0,0,0,0,6,3] [] Required := by
  refine priced 10003 [(303,p 0x1b6db5d524e622414834618830c2),(152,p 0x1b6db5d324e622394834618830c2),(606,p 0x1b6d755324e61e314824418820c2),(151,p 0x1b6d555320e61e314824418820c2),(152,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step2491 : Forces 14 118 8 [1,4,0,0,7,2,0,0,0,0,0,6,3] [] Required := by
  refine collision 4 6 11 13 9 ?_
  decide +kernel

theorem step2492 : Forces 14 118 8 [1,4,0,0,0,2,7,0,0,0,0,6,3] [] Required := by
  refine collision 5 7 11 13 9 ?_
  decide +kernel

theorem step5912 : Forces 14 118 9 [1,4,0,0,0,2,0,7,0,0,0,6,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23500 : Forces 14 118 11 [1,4,8,0,0,2,0,7,0,0,0,6,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step23501 : Forces 14 118 11 [1,4,8,10,0,2,0,7,0,0,0,6,3] [] Required := by
  refine priced 10003 [(114,p 0x6db6cd4a0a9473131ca40c51862883142),(113,p 0x6db6cb4a0a9473131ca40c51862883142),(228,p 0x6db6cb4a0a9273111ca40c51862883142),(454,p 0xdb6b94941324e61e3148),(227,p 0xdb6a92941120e61e3148),(228,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step23502 : Forces 14 118 11 [1,4,8,0,10,2,0,7,0,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step23503 : Forces 14 118 11 [1,4,8,0,0,2,10,7,0,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step23504 : Forces 14 118 11 [1,4,8,0,0,2,0,7,10,0,0,6,3] [] Required := by
  refine priced 10001 [(25,p 0x6db35491aa41528e62688e41862083102),(544,p 0x6db35491aa41528e62678c41862083102),(25,p 0x6db354918a41528e62678c41862083102),(446,p 0x36b94a49120e61a48841842082102),(74,p 0x3652944473986922106),(223,p 0xd94a5111ce61a2108),(74,p 0xd94a50f1ce61a2108)] ?_
  decide +kernel

theorem step23505 : Forces 14 118 11 [1,4,8,0,0,2,0,7,0,10,0,6,3] [] Required := by
  refine priced 10000 [(238,p 0x6cd5a8d9a941528e62678c41862083102),(238,p 0x6cd5a8d96941528e62678c41862083102),(476,p 0x6cd5a8a94941120e61e68841842082102),(477,p 0x1b2d6a2a4a504483986922106)] ?_
  decide +kernel

theorem step23506 : Forces 14 118 11 [1,4,8,0,0,2,0,7,0,0,10,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x36a94941320e61e68841842082102),(476,p 0x2a99294111ce61a2108),(952,p 0x55325281a2108)] ?_
  decide +kernel

theorem step12568 : Forces 14 118 10 [1,4,8,0,0,2,0,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step23500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23501⟩, step23502⟩, True.intro⟩, step23503⟩, True.intro⟩, step23504⟩, step23505⟩, step23506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5913 : Forces 14 118 9 [1,4,8,0,0,2,0,7,0,0,0,6,3] [] Required := by
  refine advance 11 13 ?_ step12568
  decide +kernel

theorem step5914 : Forces 14 118 9 [1,4,0,8,0,2,0,7,0,0,0,6,3] [] Required := by
  refine priced 10002 [(123,p 0xdb6d9a941528e626414834618830c2),(278,p 0xdb6d96941324e622394834618830c2),(93,p 0xdb6c94941324e622394834418820c2),(463,p 0xdb6b94941324e61e314824418820c2),(123,p 0xdb6a94941324e61e314824418820c2),(31,p 0xdb6a92941324e61e314824418820c2),(124,p 0xdb6a92941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5915 : Forces 14 118 9 [1,4,0,0,8,2,0,7,0,0,0,6,3] [] Required := by
  refine priced 9999 [(606,p 0xdb6d98941524e612728f34618830c2),(227,p 0xdb6a94941120e610728d24418820c2),(303,p 0xdb2a92941120e60e728b1c318818c2),(152,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step5916 : Forces 14 118 9 [1,4,0,0,0,2,8,7,0,0,0,6,3] [] Required := by
  refine priced 9996 [(370,p 0xdb6d9a940a49c524c4d134618830c2),(741,p 0x6db54a4a04a4e3cd24418820c2),(370,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step5917 : Forces 14 118 9 [1,4,0,0,0,2,0,7,8,0,0,6,3] [] Required := by
  refine priced 10004 [(86,p 0xdb66a9235482a51cc4d134618830c2),(230,p 0xdb66a9235482a51cc4cf34618830c2),(86,p 0xdb66a9235482a49cc4cf34618830c2),(87,p 0xdb66a9231482a49cc4cf34618830c2),(316,p 0xdb65a9229482649cc3cd24418820c2),(229,p 0x6d929492641cc34d24418820c2),(288,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step5918 : Forces 14 118 9 [1,4,0,0,0,2,0,7,0,8,0,6,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282a51cc4cf34618830c2),(416,p 0xd9ab51529282641cc44d24418820c2),(417,p 0xd9ab51529282241cc3cb24418820c2)] ?_
  decide +kernel

theorem step23507 : Forces 14 118 11 [1,4,0,0,0,2,0,7,0,0,8,6,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23508 : Forces 14 118 11 [1,4,10,0,0,2,0,7,0,0,8,6,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step23509 : Forces 14 118 11 [1,4,0,10,0,2,0,7,0,0,8,6,3] [] Required := by
  refine priced 10004 [(385,p 0x36d9a941528e626414834618830c2),(384,p 0x36b94941324e61e314824418820c2),(257,p 0x32a92941120e61e314824418820c2),(128,p 0x32a92941120e61a314824418820c2),(128,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23510 : Forces 14 118 11 [1,4,0,0,10,2,0,7,0,0,8,6,3] [] Required := by
  refine priced 10002 [(515,p 0x36d9a941524e612729134618830c2),(73,p 0x36a94941120e60e728d24418820c2),(74,p 0x36a92941120e60e728d24318818c2),(220,p 0x195494a088e730b1c318818c2),(809,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23511 : Forces 14 118 11 [1,4,0,0,0,2,10,7,0,0,8,6,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step23512 : Forces 14 118 11 [1,4,0,0,0,2,0,7,10,0,8,6,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step23513 : Forces 14 118 11 [1,4,0,0,0,2,0,7,0,10,8,6,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12569 : Forces 14 118 10 [1,4,0,0,0,2,0,7,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step23507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23508⟩, step23509⟩, step23510⟩, True.intro⟩, step23511⟩, True.intro⟩, step23512⟩, step23513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5919 : Forces 14 118 9 [1,4,0,0,0,2,0,7,0,0,8,6,3] [] Required := by
  refine advance 11 13 ?_ step12569
  decide +kernel

theorem step2493 : Forces 14 118 8 [1,4,0,0,0,2,0,7,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step5912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5913⟩, step5914⟩, step5915⟩, True.intro⟩, step5916⟩, True.intro⟩, step5917⟩, step5918⟩, step5919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5920 : Forces 14 118 9 [1,4,0,0,0,2,0,0,7,0,0,6,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5921 : Forces 14 118 9 [1,4,8,0,0,2,0,0,7,0,0,6,3] [] Required := by
  refine priced 10003 [(154,p 0xdb66a9265528e62678e41862083102),(154,p 0xdb66a9265528e62278c41862083102),(154,p 0xdb66a925d528e62278c41862083102),(307,p 0xdb65a9255324e61e68841842082102),(308,p 0x36a94a4934473986922106),(615,p 0x36a94a4933c73986922106),(154,p 0x2e529444f1ce61a2108)] ?_
  decide +kernel

theorem step5922 : Forces 14 118 9 [1,4,0,8,0,2,0,0,7,0,0,6,3] [] Required := by
  refine priced 10002 [(123,p 0xdb66a926d528e626414834618830c2),(278,p 0xdb66a925d324e622394834618830c2),(93,p 0xdb6629255324e622394834418820c2),(463,p 0xdb65a9255324e61e314824418820c2),(123,p 0xdb6529255324e61e314824418820c2),(31,p 0xdb652924d324e61e314824418820c2),(124,p 0xdb652924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step5923 : Forces 14 118 9 [1,4,0,0,8,2,0,0,7,0,0,6,3] [] Required := by
  refine priced 10000 [(190,p 0xdb66a9265524e612728f34618830c2),(381,p 0xdb66a925d524e612728f34618830c2),(191,p 0xdb66a925d524e612728f2c518828c2),(190,p 0xdae52924d11ce60e728b1c318818c2),(286,p 0x6d729492688e73091c318818c2),(286,p 0x5ad6)] ?_
  decide +kernel

theorem step5924 : Forces 14 118 9 [1,4,0,0,0,2,8,0,7,0,0,6,3] [] Required := by
  refine priced 10000 [(408,p 0xdb66a925ca41c520c4cf34618830c2),(136,p 0xdb65a9254941c4a0c3cd24418820c2),(612,p 0xdb65a924c941c4a0c3cd24418820c2),(137,p 0x6d7294926420e3c91c318818c2),(68,p 0x64a52842103491c318818c2)] ?_
  decide +kernel

theorem step5925 : Forces 14 118 9 [1,4,0,0,0,2,0,8,7,0,0,6,3] [] Required := by
  refine priced 9999 [(476,p 0xdb66a9235482a49cc4cf34618830c2),(476,p 0xdb25a9229482649cc3cd24418820c2),(119,p 0xdb25a9229482649cc34d24418820c2),(239,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step5926 : Forces 14 118 9 [1,4,0,0,0,2,0,0,7,8,0,6,3] [] Required := by
  refine priced 10001 [(379,p 0xd9ab50d5a4caa51cc4cf34618830c2),(227,p 0xd9ab50d5a4baa49cc44f34518828c2),(227,p 0xd9ab50d5a4aa649cc3cd24418820c2),(152,p 0x6cd5a8aa641cc3cd24418820c2),(303,p 0xc5ac89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step23514 : Forces 14 118 11 [1,4,0,0,0,2,0,0,7,0,8,6,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23515 : Forces 14 118 11 [1,4,10,0,0,2,0,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step23516 : Forces 14 118 11 [1,4,0,10,0,2,0,0,7,0,8,6,3] [] Required := by
  refine priced 10003 [(417,p 0x366a925d324e626394834618830c2),(833,p 0x365a9255324e61e314824418820c2)] ?_
  decide +kernel

theorem step23517 : Forces 14 118 11 [1,4,0,0,10,2,0,0,7,0,8,6,3] [] Required := by
  refine priced 10003 [(667,p 0x366a9265528e612728f34618830c2),(333,p 0x2e52924d11ce60e728d1c318818c2),(333,p 0x294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step23518 : Forces 14 118 11 [1,4,0,0,0,2,10,0,7,0,8,6,3] [] Required := by
  refine priced 10004 [(132,p 0x366a9254941c4a0c44f34618830c2),(657,p 0x36629254941c4a0c44f24418820c2),(527,p 0x365a924c941c4a0c3cd24418820c2),(395,p 0xa52842103491c318818c2),(131,p 0x842069218c6)] ?_
  decide +kernel

theorem step23519 : Forces 14 118 11 [1,4,0,0,0,2,0,10,7,0,8,6,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step23520 : Forces 14 118 11 [1,4,0,0,0,2,0,0,7,10,8,6,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step12570 : Forces 14 118 10 [1,4,0,0,0,2,0,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step23514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23515⟩, step23516⟩, step23517⟩, True.intro⟩, step23518⟩, step23519⟩, True.intro⟩, step23520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5927 : Forces 14 118 9 [1,4,0,0,0,2,0,0,7,0,8,6,3] [] Required := by
  refine advance 11 13 ?_ step12570
  decide +kernel

theorem step2494 : Forces 14 118 8 [1,4,0,0,0,2,0,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step5920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5921⟩, step5922⟩, step5923⟩, True.intro⟩, step5924⟩, step5925⟩, True.intro⟩, step5926⟩, step5927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2495 : Forces 14 118 8 [1,4,0,0,0,2,0,0,0,7,0,6,3] [] Required := by
  refine priced 10003 [(118,p 0x1b356a36caa51cc4cf34618830c2),(353,p 0x1b356a36baa51cc44f34618830c2),(235,p 0x1b356a2eaa649cc44d24418820c2),(353,p 0x1b356a2eaa241cc3cd24418820c2),(117,p 0x1b316a2a9a241cc3c924318818c2),(118,p 0x1b2d6a2a9a241cc3491c318818c2)] ?_
  decide +kernel

theorem step5928 : Forces 14 118 9 [1,4,0,0,0,2,0,0,0,0,7,6,3] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5929 : Forces 14 118 9 [1,4,8,0,0,2,0,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step5930 : Forces 14 118 9 [1,4,0,8,0,2,0,0,0,0,7,6,3] [] Required := by
  refine priced 10002 [(123,p 0x6db6d528e626414834618830c2),(278,p 0x6db5d324e622394834618830c2),(93,p 0x6d955324e622394834418820c2),(463,p 0x6d755324e61e314824418820c2),(123,p 0x6d555324e61e314824418820c2),(31,p 0x6d54d324e61e314824418820c2),(124,p 0x6d54d320e61e314824418820c2)] ?_
  decide +kernel

theorem step5931 : Forces 14 118 9 [1,4,0,0,8,2,0,0,0,0,7,6,3] [] Required := by
  refine priced 50 [(3,p 0x6db65524e612728f34618830c2),(1,p 0x6d54d120e60e728d24318818c2),(1,p 0x6554d11ce60e728b1c318818c2),(2,p 0x2e9a688e730b1c318818c2),(1,p 0x55344f1ce61218c6)] ?_
  decide +kernel

theorem step5932 : Forces 14 118 9 [1,4,0,0,0,2,8,0,0,0,7,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d74c941c420c3cd24418820c2),(238,p 0x2a9a6420e3491c318818c2),(238,p 0x2a9a2420e3491c318818c2),(714,p 0x154d121071a2108),(238,p 0x55321081a2108),(1191,p 0x4a52)] ?_
  decide +kernel

theorem step23521 : Forces 14 118 11 [1,4,0,0,0,2,0,8,0,0,7,6,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23522 : Forces 14 118 11 [1,4,10,0,0,2,0,8,0,0,7,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x36a94941320e61e68841842082102),(476,p 0x2a99294111ce61a2108),(952,p 0x55325281a2108)] ?_
  decide +kernel

theorem step44150 : Forces 14 118 12 [1,4,0,10,0,2,0,8,0,0,7,6,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44151 : Forces 14 118 12 [1,4,11,10,0,2,0,8,0,0,7,6,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44152 : Forces 14 118 12 [1,4,0,10,11,2,0,8,0,0,7,6,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44153 : Forces 14 118 12 [1,4,0,10,0,2,11,8,0,0,7,6,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step83082 : Forces 14 118 13 [1,4,0,10,0,2,0,8,11,0,7,6,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83083 : Forces 14 118 13 [1,4,12,10,0,2,0,8,11,0,7,6,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83084 : Forces 14 118 13 [1,4,0,10,12,2,0,8,11,0,7,6,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83085 : Forces 14 118 13 [1,4,0,10,0,2,12,8,11,0,7,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83086 : Forces 14 118 13 [1,4,0,10,0,2,0,8,11,12,7,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step44154 : Forces 14 118 12 [1,4,0,10,0,2,0,8,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step83082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83083⟩, True.intro⟩, step83084⟩, True.intro⟩, step83085⟩, True.intro⟩, True.intro⟩, step83086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44155 : Forces 14 118 12 [1,4,0,10,0,2,0,8,0,11,7,6,3] [] Required := by
  refine priced 9996 [(180,p 0xd9a941728e626414834618830c2),(90,p 0xd9a941524e622414834618830c2),(45,p 0xd9a941524e622394834618830c2),(90,p 0xd96941524e622394834618830c2),(856,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step23523 : Forces 14 118 11 [1,4,0,10,0,2,0,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step44150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44151⟩, True.intro⟩, step44152⟩, True.intro⟩, step44153⟩, True.intro⟩, step44154⟩, step44155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23524 : Forces 14 118 11 [1,4,0,0,10,2,0,8,0,0,7,6,3] [] Required := by
  refine priced 10002 [(515,p 0x36d9a941524e612729134618830c2),(73,p 0x36a94941120e60e728d24418820c2),(74,p 0x36a92941120e60e728d24318818c2),(220,p 0x195494a088e730b1c318818c2),(809,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23525 : Forces 14 118 11 [1,4,0,0,0,2,10,8,0,0,7,6,3] [] Required := by
  refine priced 9999 [(345,p 0x36b94940a49c4a4c44f2c518820c2),(345,p 0x36b94940a49c4a4c44f24418820c2),(344,p 0x36a94940949c4a4c44d24418820c2),(345,p 0x1b54a4a04a4e3cd24418820c2),(345,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step44156 : Forces 14 118 12 [1,4,0,0,0,2,0,8,10,0,7,6,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44157 : Forces 14 118 12 [1,4,11,0,0,2,0,8,10,0,7,6,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step83087 : Forces 14 118 13 [1,4,0,11,0,2,0,8,10,0,7,6,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83088 : Forces 14 118 13 [1,4,12,11,0,2,0,8,10,0,7,6,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83089 : Forces 14 118 13 [1,4,0,11,12,2,0,8,10,0,7,6,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83090 : Forces 14 118 13 [1,4,0,11,0,2,12,8,10,0,7,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83091 : Forces 14 118 13 [1,4,0,11,0,2,0,8,10,12,7,6,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44158 : Forces 14 118 12 [1,4,0,11,0,2,0,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step83087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83088⟩, True.intro⟩, step83089⟩, True.intro⟩, step83090⟩, True.intro⟩, True.intro⟩, step83091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44159 : Forces 14 118 12 [1,4,0,0,11,2,0,8,10,0,7,6,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44160 : Forces 14 118 12 [1,4,0,0,0,2,11,8,10,0,7,6,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44161 : Forces 14 118 12 [1,4,0,0,0,2,0,8,10,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step23526 : Forces 14 118 11 [1,4,0,0,0,2,0,8,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step44156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44157⟩, step44158⟩, step44159⟩, True.intro⟩, step44160⟩, True.intro⟩, True.intro⟩, step44161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23527 : Forces 14 118 11 [1,4,0,0,0,2,0,8,0,10,7,6,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12571 : Forces 14 118 10 [1,4,0,0,0,2,0,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step23521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23522⟩, step23523⟩, step23524⟩, True.intro⟩, step23525⟩, True.intro⟩, step23526⟩, step23527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5933 : Forces 14 118 9 [1,4,0,0,0,2,0,8,0,0,7,6,3] [] Required := by
  refine advance 11 13 ?_ step12571
  decide +kernel

theorem step23528 : Forces 14 118 11 [1,4,0,0,0,2,0,0,8,0,7,6,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23529 : Forces 14 118 11 [1,4,10,0,0,2,0,0,8,0,7,6,3] [] Required := by
  refine priced 10001 [(1667,p 0x2e52924d11ce61a58841842082102),(1666,p 0x2a52924cf1ce61a2108),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step23530 : Forces 14 118 11 [1,4,0,10,0,2,0,0,8,0,7,6,3] [] Required := by
  refine priced 10004 [(152,p 0x366a926d528e626414834618830c2),(303,p 0x366a925d324e622394834618830c2),(303,p 0x365a9255324e61e314824418820c2),(454,p 0x365a924d324e61e314824418820c2)] ?_
  decide +kernel

theorem step23531 : Forces 14 118 11 [1,4,0,0,10,2,0,0,8,0,7,6,3] [] Required := by
  refine priced 10003 [(667,p 0x366a9265528e612728f34618830c2),(333,p 0x2e52924d11ce60e728d1c318818c2),(333,p 0x294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step23532 : Forces 14 118 11 [1,4,0,0,0,2,10,0,8,0,7,6,3] [] Required := by
  refine priced 10004 [(132,p 0x366a9254941c4a0c44f34618830c2),(657,p 0x36629254941c4a0c44f24418820c2),(527,p 0x365a924c941c4a0c3cd24418820c2),(395,p 0xa52842103491c318818c2),(131,p 0x842069218c6)] ?_
  decide +kernel

theorem step23533 : Forces 14 118 11 [1,4,0,0,0,2,0,10,8,0,7,6,3] [] Required := by
  refine priced 10002 [(323,p 0x366a9235482a51cc4d134618830c2),(107,p 0x366a9231482649cc44f34618830c2),(538,p 0x365a9229482649cc3cd24418820c2),(537,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step23534 : Forces 14 118 11 [1,4,0,0,0,2,0,0,8,10,7,6,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12572 : Forces 14 118 10 [1,4,0,0,0,2,0,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step23528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23529⟩, step23530⟩, step23531⟩, True.intro⟩, step23532⟩, step23533⟩, True.intro⟩, step23534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5934 : Forces 14 118 9 [1,4,0,0,0,2,0,0,8,0,7,6,3] [] Required := by
  refine advance 11 13 ?_ step12572
  decide +kernel

theorem step5935 : Forces 14 118 9 [1,4,0,0,0,2,0,0,0,8,7,6,3] [] Required := by
  refine priced 10000 [(314,p 0x36daa51cc4d134618830c2),(210,p 0x32aa649cc3cd24418820c2),(209,p 0x2e9a641cc3cd24418820c2),(157,p 0x2e9a241cc3cd24418820c2),(209,p 0x2a9a241cc3cd24418820c2),(419,p 0x2699e39cc3491c318818c2),(262,p 0x4d13c739869218c6),(210,p 0x4c84202108)] ?_
  decide +kernel

theorem step2496 : Forces 14 118 8 [1,4,0,0,0,2,0,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step5928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5929⟩, step5930⟩, step5931⟩, True.intro⟩, step5932⟩, step5933⟩, step5934⟩, step5935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1324 : Forces 14 118 7 [1,4,0,0,0,2,0,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step2488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2489⟩, step2490⟩, step2491⟩, True.intro⟩, step2492⟩, step2493⟩, step2494⟩, step2495⟩, step2496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204 : Forces 14 118 5 [1,0,4,0,0,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(278,p 0xdb6db6caa51cc44f18831a3082),(278,p 0xdb6db6baa51cc44f18831a3082),(138,p 0xdb6db2aa649cc44d1883122082),(139,p 0xdb6baa9a241cc3491083122082),(417,p 0xdb6baa9a241cc34910830e1882),(278,p 0x36daa9a278e730d10840e1882)] ?_
  decide +kernel

theorem step205 : Forces 14 118 5 [1,0,0,4,0,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10003 [(213,p 0xdb6db6caa49cc44829069a3082),(425,p 0xdb6db2aa649cc3c72906922082),(213,p 0xdb6daeaa649cc3c72905922082),(426,p 0xdb6daaaa641cc3c62904922082),(212,p 0xd96b59321080a1082),(213,p 0x1ac61321080a1082),(213,p 0x358c0a1082)] ?_
  decide +kernel

theorem step206 : Forces 14 118 5 [1,0,0,0,4,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(59,p 0xdb6db6caa51cc24e52279a3082),(24,p 0xdb6db6caa49cc24e52279a3082),(238,p 0xdb6db6caa49cc24e52269a3082),(143,p 0xdb6db6ca649cc24e52269a3082),(24,p 0xdb6db6ba649cc24e52269a3082),(59,p 0xdb6db6ba649cc24e51e69a3082),(95,p 0xdb6db6ba649cc20e51e6962882),(83,p 0xdb6daeba649cc20e51e6962882),(72,p 0xdb6daeaa241cc20e51a58e1882),(380,p 0x36db2aa688e730739438e1882),(24,p 0x6d75d344739c38e1882),(600,p 0x358c0a1082)] ?_
  decide +kernel

theorem step207 : Forces 14 118 5 [1,0,0,0,0,2,4,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0xdb6db6d9a838d418aa279e3882),(114,p 0xdb6db6a94838a41899e79e3882),(254,p 0xdb6db2a92838941879e6922082),(41,p 0xdb6daea92838941879a4922082),(244,p 0xdb6dae992838941879a4922082),(10,p 0xdb6daa992838841879a4922082),(285,p 0xdb6caa992838841879a4922082),(232,p 0xdb6caa990838841879238e1882),(159,p 0x6b185494a438a1082),(422,p 0x358c0a1082)] ?_
  decide +kernel

theorem step208 : Forces 14 118 5 [1,0,0,0,0,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 10000 [(202,p 0xdb6db66a5054a3989a269a3082),(202,p 0xdb6db66a5054939899e69a3082),(707,p 0xdb6daa52504c839879a4922082),(303,p 0xdb6aa64a5044739869238e1882),(253,p 0x358c0a1082)] ?_
  decide +kernel

theorem step209 : Forces 14 118 5 [1,0,0,0,0,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9aa49954a39899e79a3082),(229,p 0xdb6d9aa49954a39899e69a3082),(91,p 0xdb6d9aa49754a39899e69a3082),(46,p 0xdb6d9aa4974c939879e6922082),(137,p 0xdb6d9aa4974c939879a6922082),(45,p 0xdb6d9aa4954c939879a6922082),(46,p 0xdb6d98a4954c939879a4922082),(46,p 0xdb6d98a4934c939879a4922082),(319,p 0xdb6c96a4934c939879a4922082),(229,p 0x36d94a5133c739869238e1882),(570,p 0x358c0a1082)] ?_
  decide +kernel

theorem step210 : Forces 14 118 5 [1,0,0,0,0,2,0,0,0,4,0,0,3] [] Required := by
  refine priced 9999 [(262,p 0xdb66ad46d954a39899e69a3082),(59,p 0xdb66ad46d754a39889e6962882),(87,p 0xdb66ad46d754939889e6962882),(29,p 0xdb66ad46d754939889e6922082),(29,p 0xdb66ad465554939889e6922082),(30,p 0xdb66ad465554939889a5922082),(175,p 0xdb66ad45d54c839889a4922082),(320,p 0xdb66ad45554c839879a4922082),(175,p 0xdb66ad455544839879a4922082),(233,p 0xdb25ad45513c739869238e1882),(365,p 0x358c0a1082)] ?_
  decide +kernel

theorem step211 : Forces 14 118 5 [1,0,0,0,0,2,0,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(268,p 0xd9ac59b6db5493989a269a3082),(178,p 0xd9ac59b6d74c939889e6922082),(90,p 0xd9ac59b5d54c939889a4922082),(312,p 0xd9ac59b5d34c939879a4922082),(313,p 0xd9ac59b5d344839879a4922082),(357,p 0xd9ac5954d33c739869238e1882),(89,p 0x631821080a1082),(89,p 0x318c0a1082)] ?_
  decide +kernel

theorem step513 : Forces 14 118 6 [1,0,0,0,0,2,0,0,0,0,0,4,3] [5] Required := by
  refine priced 58 [(4,p 0x6db6d754939889e6962882),(2,p 0x6db5554c839879a4922082),(2,p 0x6d54d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step5936 : Forces 14 118 9 [1,5,0,0,0,2,0,0,0,0,0,4,3] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
