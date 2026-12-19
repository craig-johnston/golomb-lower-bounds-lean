import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12876 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step12877 : Forces 14 118 10 [1,3,9,0,0,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0xdb6dae520e29062678e41862083102),(588,p 0xdb6baa4a0e25061e68841842082102),(294,p 0xdb6aaa4a0e21061e68841842082102),(589,p 0x1955321081a2108)] ?_
  decide +kernel

theorem step12878 : Forces 14 118 10 [1,3,0,9,0,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 10003 [(175,p 0xdb6dae520e29062641483c618830c2),(176,p 0xdb6daa4a0e250622394834418820c2),(351,p 0xdb6baa4a0e25061e394824418820c2),(351,p 0xdb6aaa4a0e21061e314824418820c2),(351,p 0xdb6aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12879 : Forces 14 118 10 [1,3,0,0,9,6,8,0,0,0,0,2,5] [] Required := by
  refine priced 10001 [(800,p 0xdb6daa520e250610828f34518828c2),(133,p 0x6d9553250710830b1c318818c2),(267,p 0x6d9553210710830b1c318818c2),(133,p 0x6d5553210710830b1c318818c2),(134,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step12880 : Forces 14 118 10 [1,3,0,0,0,6,8,9,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step24169 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step24170 : Forces 14 118 11 [1,3,10,0,0,6,8,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step24171 : Forces 14 118 11 [1,3,0,10,0,6,8,0,9,0,0,2,5] [] Required := by
  refine priced 10006 [(152,p 0x6db354932520e29062641483c618830c2),(757,p 0x6db31492a4a0e25061e39482c418820c2),(152,p 0x6d929492a4a0e25061e314824418820c2),(303,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24172 : Forces 14 118 11 [1,3,0,0,10,6,8,0,9,0,0,2,5] [] Required := by
  refine priced 10001 [(571,p 0x6db35492a520e250612828f34518828c2),(286,p 0x6db35492a4a0e250610828f2c518828c2),(286,p 0x36c94a493210710830b1c318818c2),(286,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step24173 : Forces 14 118 11 [1,3,0,0,0,6,8,10,9,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db354918a40a51c528c4d134618830c2),(1,p 0x36d94a48a520528e44d24418820c2),(2,p 0x1b6ca52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24174 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,10,0,2,5] [] Required := by
  refine priced 10000 [(811,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(270,p 0x6cd5a862d254941c4a0c3cd24418820c2),(270,p 0x316b26420e3491c318818c2)] ?_
  decide +kernel

theorem step24175 : Forces 14 118 11 [1,3,0,0,0,6,8,0,9,0,10,2,5] [] Required := by
  refine priced 10000 [(513,p 0x366a9254941c4a0c44f24418820c2),(1025,p 0x3652924c941c420c3cd24418820c2),(257,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step12881 : Forces 14 118 10 [1,3,0,0,0,6,8,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24170⟩, step24171⟩, step24172⟩, True.intro⟩, True.intro⟩, step24173⟩, True.intro⟩, step24174⟩, step24175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24176 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,9,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step24177 : Forces 14 118 11 [1,3,10,0,0,6,8,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step24178 : Forces 14 118 11 [1,3,0,10,0,6,8,0,0,9,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394834518828c2),(1,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24179 : Forces 14 118 11 [1,3,0,0,10,6,8,0,0,9,0,2,5] [] Required := by
  refine priced 10001 [(357,p 0x6cd5a8daa520e290612828f34618830c2),(357,p 0x6cd5a8daa520e250610828f34518828c2),(715,p 0x3662d4553210710830b1c318818c2)] ?_
  decide +kernel

theorem step24180 : Forces 14 118 11 [1,3,0,0,0,6,8,10,0,9,0,2,5] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step24181 : Forces 14 118 11 [1,3,0,0,0,6,8,0,10,9,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24182 : Forces 14 118 11 [1,3,0,0,0,6,8,0,0,9,10,2,5] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c4a0c44f2c518828c2),(357,p 0x154c941c420c3cb24418820c2),(358,p 0x154c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step12882 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step24176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24177⟩, step24178⟩, step24179⟩, True.intro⟩, True.intro⟩, step24180⟩, step24181⟩, True.intro⟩, step24182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12883 : Forces 14 118 10 [1,3,0,0,0,6,8,0,0,0,9,2,5] [] Required := by
  refine priced 10002 [(870,p 0x6db54941c4a0c44f2c418820c2),(434,p 0x6554c841c420c3cd24418820c2),(435,p 0x2a9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step6108 : Forces 14 118 9 [1,3,0,0,0,6,8,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12877⟩, step12878⟩, step12879⟩, True.intro⟩, True.intro⟩, step12880⟩, step12881⟩, step12882⟩, step12883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12884 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12885 : Forces 14 118 10 [1,3,9,0,0,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 10000 [(303,p 0xdb6d98941528e62678c41862083102),(909,p 0xdb6a94941320e61e68841842082102),(152,p 0xcaa99294111ce61a2108),(454,p 0x32aa64a501ce71a2108)] ?_
  decide +kernel

theorem step12886 : Forces 14 118 10 [1,3,0,9,0,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 9997 [(333,p 0xdb6d98941524e626414834618830c2),(1000,p 0xdb6a94941320e61e314824418820c2),(334,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step24183 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24184 : Forces 14 118 11 [1,3,10,0,9,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 10006 [(556,p 0x6db6cd4a0a94730939488e41862083102),(555,p 0xcaa4a523c73982108),(1111,p 0x32a92948739c2108)] ?_
  decide +kernel

theorem step24185 : Forces 14 118 11 [1,3,0,10,9,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step24186 : Forces 14 118 11 [1,3,0,0,9,6,10,8,0,0,0,2,5] [] Required := by
  refine priced 10002 [(470,p 0x6db6cc4a0524e292612929134618830c2),(335,p 0x1b6d5292812938d2c418820c2),(403,p 0xdb2a92940b1c318818c2),(269,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24187 : Forces 14 118 11 [1,3,0,0,9,6,0,8,10,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step45008 : Forces 14 118 12 [1,3,0,0,9,6,0,8,0,10,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step45009 : Forces 14 118 12 [1,3,11,0,9,6,0,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step45010 : Forces 14 118 12 [1,3,0,11,9,6,0,8,0,10,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45011 : Forces 14 118 12 [1,3,0,0,9,6,11,8,0,10,0,2,5] [] Required := by
  refine priced 9998 [(485,p 0x366ad46cc4a0524e292612929134618830c2),(292,p 0xd9ab515292812938d2c418820c2),(582,p 0x6cc5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step45012 : Forces 14 118 12 [1,3,0,0,9,6,0,8,11,10,0,2,5] [] Required := by
  refine priced 10004 [(541,p 0x366ad435691ab41728e612729134618830c2),(180,p 0x366ad435691ab41524e610728d34618830c2),(270,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step45013 : Forces 14 118 12 [1,3,0,0,9,6,0,8,0,10,11,2,5] [] Required := by
  refine priced 7 [(1,p 0xc94941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step24188 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step45008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45009⟩, step45010⟩, True.intro⟩, True.intro⟩, step45011⟩, True.intro⟩, step45012⟩, True.intro⟩, step45013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24189 : Forces 14 118 11 [1,3,0,0,9,6,0,8,0,0,10,2,5] [] Required := by
  refine priced 10005 [(570,p 0x36d9a941524e612729134618830c2),(316,p 0x36a92941120e60e728d24318818c2),(127,p 0x195494a088e730b1c318818c2),(190,p 0x154c94a088e73091c318818c2),(316,p 0x5494a478e73091c318818c2)] ?_
  decide +kernel

theorem step12887 : Forces 14 118 10 [1,3,0,0,9,6,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24184⟩, step24185⟩, True.intro⟩, True.intro⟩, step24186⟩, True.intro⟩, step24187⟩, step24188⟩, step24189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12888 : Forces 14 118 10 [1,3,0,0,0,6,9,8,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step24190 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24191 : Forces 14 118 11 [1,3,10,0,0,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 10005 [(541,p 0x6db354918a41528e62678c41862083102),(270,p 0x6d9294914a41320e61a58841842082102),(540,p 0xdaa52924473986922106),(541,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step45014 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45015 : Forces 14 118 12 [1,3,11,10,0,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 10000 [(294,p 0x36d9aa48d520a9473131ca40c51862883142),(588,p 0xdb65a9229482649cc3c62902946),(589,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step45016 : Forces 14 118 12 [1,3,0,10,11,6,0,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step45017 : Forces 14 118 12 [1,3,0,10,0,6,11,8,9,0,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step45018 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83619 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83620 : Forces 14 118 13 [1,3,12,10,0,6,0,8,9,0,11,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83621 : Forces 14 118 13 [1,3,0,10,12,6,0,8,9,0,11,2,5] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step83622 : Forces 14 118 13 [1,3,0,10,0,6,12,8,9,0,11,2,5] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step83623 : Forces 14 118 13 [1,3,0,10,0,6,0,8,9,12,11,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45019 : Forces 14 118 12 [1,3,0,10,0,6,0,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step83619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83620⟩, True.intro⟩, step83621⟩, True.intro⟩, step83622⟩, True.intro⟩, True.intro⟩, step83623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24192 : Forces 14 118 11 [1,3,0,10,0,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step45014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45015⟩, True.intro⟩, step45016⟩, True.intro⟩, step45017⟩, True.intro⟩, True.intro⟩, step45018⟩, step45019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24193 : Forces 14 118 11 [1,3,0,0,10,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24194 : Forces 14 118 11 [1,3,0,0,0,6,10,8,9,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db354918a40a51c528c4d134618830c2),(1,p 0x36d94a48a520528e44d24418820c2),(2,p 0x1b6ca52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24195 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,10,0,2,5] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step24196 : Forces 14 118 11 [1,3,0,0,0,6,0,8,9,0,10,2,5] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step12889 : Forces 14 118 10 [1,3,0,0,0,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24191⟩, step24192⟩, step24193⟩, True.intro⟩, step24194⟩, True.intro⟩, True.intro⟩, step24195⟩, step24196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12890 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,9,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xd9ab51b35282a51cc4cf34618830c2),(953,p 0xd9ab51529282641cc3cd24418820c2),(159,p 0x1ab59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24197 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,0,9,2,5] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24198 : Forces 14 118 11 [1,3,10,0,0,6,0,8,0,0,9,2,5] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e68841842082102),(1,p 0x2e99294111ce61a2108),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step24199 : Forces 14 118 11 [1,3,0,10,0,6,0,8,0,0,9,2,5] [] Required := by
  refine priced 9996 [(333,p 0x36d9a941524e626414834618830c2),(667,p 0x36a94941320e61e314824418820c2),(333,p 0x36a92941320e61e314824418820c2)] ?_
  decide +kernel

theorem step24200 : Forces 14 118 11 [1,3,0,0,10,6,0,8,0,0,9,2,5] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step24201 : Forces 14 118 11 [1,3,0,0,0,6,10,8,0,0,9,2,5] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step24202 : Forces 14 118 11 [1,3,0,0,0,6,0,8,10,0,9,2,5] [] Required := by
  refine priced 9 [(1,p 0x36629229482641cc3cd24418820c2),(1,p 0x294a2239cc3491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step24203 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,10,9,2,5] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12891 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step24197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24198⟩, step24199⟩, step24200⟩, True.intro⟩, step24201⟩, True.intro⟩, step24202⟩, step24203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6109 : Forces 14 118 9 [1,3,0,0,0,6,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12885⟩, step12886⟩, step12887⟩, True.intro⟩, step12888⟩, True.intro⟩, step12889⟩, step12890⟩, step12891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12892 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12893 : Forces 14 118 10 [1,3,9,0,0,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 9998 [(204,p 0xdb66a9265528e62678c41862083102),(408,p 0xdb65a9255320e61e68a41842082102),(204,p 0xdb6529255320e61e68841842082102),(408,p 0xdaa52924d11ce61a58841842082102),(1225,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step24204 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24205 : Forces 14 118 11 [1,3,10,9,0,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 10001 [(417,p 0x6db35492ea9473111ca40c51862883142),(416,p 0x1b6cc524aa649cc3c62903146),(834,p 0x36a94a493447398314a)] ?_
  decide +kernel

theorem step24206 : Forces 14 118 11 [1,3,0,9,10,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step24207 : Forces 14 118 11 [1,3,0,9,0,6,10,0,8,0,0,2,5] [] Required := by
  refine priced 10006 [(152,p 0x6db354932520e29062641483c618830c2),(757,p 0x6db31492a4a0e25061e39482c418820c2),(152,p 0x6d929492a4a0e25061e314824418820c2),(303,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45020 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45021 : Forces 14 118 12 [1,3,11,9,0,6,0,10,8,0,0,2,5] [] Required := by
  refine priced 10000 [(294,p 0x36d9aa48d520a9473131ca40c51862883142),(588,p 0xdb65a9229482649cc3c62902946),(589,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step45022 : Forces 14 118 12 [1,3,0,9,11,6,0,10,8,0,0,2,5] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step45023 : Forces 14 118 12 [1,3,0,9,0,6,11,10,8,0,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x1b6cd5246290294726414834618830c2),(1000,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step45024 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step45025 : Forces 14 118 12 [1,3,0,9,0,6,0,10,8,0,11,2,5] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step24208 : Forces 14 118 11 [1,3,0,9,0,6,0,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step45020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45021⟩, True.intro⟩, step45022⟩, True.intro⟩, step45023⟩, True.intro⟩, True.intro⟩, step45024⟩, step45025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24209 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step45026 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,0,10,2,5] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step45027 : Forces 14 118 12 [1,3,11,9,0,6,0,0,8,0,10,2,5] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step45028 : Forces 14 118 12 [1,3,0,9,11,6,0,0,8,0,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step45029 : Forces 14 118 12 [1,3,0,9,0,6,11,0,8,0,10,2,5] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step131230 : Forces 14 118 14 [1,3,0,9,0,6,0,11,8,0,10,2,5] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131231 : Forces 14 118 14 [1,3,13,9,0,6,0,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step131232 : Forces 14 118 14 [1,3,0,9,13,6,0,11,8,0,10,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step131233 : Forces 14 118 14 [1,3,0,9,0,6,13,11,8,0,10,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step131234 : Forces 14 118 14 [1,3,0,9,0,6,0,11,8,13,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83624 : Forces 14 118 13 [1,3,0,9,0,6,0,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step131230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131231⟩, True.intro⟩, step131232⟩, True.intro⟩, step131233⟩, True.intro⟩, True.intro⟩, step131234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45030 : Forces 14 118 12 [1,3,0,9,0,6,0,11,8,0,10,2,5] [] Required := by
  refine advance 10 12 ?_ step83624
  decide +kernel

theorem step45031 : Forces 14 118 12 [1,3,0,9,0,6,0,0,8,11,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step24210 : Forces 14 118 11 [1,3,0,9,0,6,0,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step45026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45027⟩, True.intro⟩, step45028⟩, True.intro⟩, step45029⟩, step45030⟩, True.intro⟩, step45031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12894 : Forces 14 118 10 [1,3,0,9,0,6,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step24204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24205⟩, True.intro⟩, step24206⟩, True.intro⟩, step24207⟩, step24208⟩, True.intro⟩, step24209⟩, step24210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12895 : Forces 14 118 10 [1,3,0,0,9,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9265528e612729134618830c2),(334,p 0xdb66a9265524e612728f34618830c2),(333,p 0xdb252924d11ce60e728b1c318818c2),(333,p 0x1b294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step24211 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step24212 : Forces 14 118 11 [1,3,10,0,0,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step24213 : Forces 14 118 11 [1,3,0,10,0,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 10006 [(152,p 0x6db354932520e29062641483c618830c2),(757,p 0x6db31492a4a0e25061e39482c418820c2),(152,p 0x6d929492a4a0e25061e314824418820c2),(303,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45032 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step45033 : Forces 14 118 12 [1,3,11,0,10,6,9,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step45034 : Forces 14 118 12 [1,3,0,11,10,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 42 [(1,p 0x1b6cd524b9483894184a0a34618830c2),(2,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step45035 : Forces 14 118 12 [1,3,0,0,10,6,9,11,8,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step45036 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,11,0,2,5] [] Required := by
  refine priced 10004 [(435,p 0x366ad4356932520e290612828f34618830c2),(145,p 0x366ad435692a520e250610828f34518828c2),(290,p 0x366ad435692a520e250610828f2c418820c2),(434,p 0x356b1084091c318818c2)] ?_
  decide +kernel

theorem step45037 : Forces 14 118 12 [1,3,0,0,10,6,9,0,8,0,11,2,5] [] Required := by
  refine priced 10003 [(702,p 0x1b35492a4a0e250610828f2c518828c2),(351,p 0x1b35492a4a0e250610828f24418820c2),(526,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step24214 : Forces 14 118 11 [1,3,0,0,10,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step45032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45033⟩, step45034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45035⟩, True.intro⟩, step45036⟩, step45037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24215 : Forces 14 118 11 [1,3,0,0,0,6,9,10,8,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24216 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,10,0,2,5] [] Required := by
  refine priced 10001 [(625,p 0x6cd5a86ad254a41c520c44f34518828c2),(78,p 0x6cd5a862d254a41c4a0c44d24418820c2),(391,p 0x6cd5a862d254941c4a0c3cd24418820c2),(312,p 0xc5ac42103491c318818c2)] ?_
  decide +kernel

theorem step24217 : Forces 14 118 11 [1,3,0,0,0,6,9,0,8,0,10,2,5] [] Required := by
  refine priced 10001 [(870,p 0x366a9254941c4a0c44f2c418820c2),(434,p 0x3252924c941c420c3cd24418820c2),(218,p 0x294a26420e3491c318818c2),(217,p 0xa52842103491c318818c2)] ?_
  decide +kernel

theorem step12896 : Forces 14 118 10 [1,3,0,0,0,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step24211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24212⟩, step24213⟩, step24214⟩, True.intro⟩, True.intro⟩, step24215⟩, True.intro⟩, step24216⟩, step24217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24218 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24219 : Forces 14 118 11 [1,3,10,0,0,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 10005 [(541,p 0x6db354918a41528e62678c41862083102),(270,p 0x6d9294914a41320e61a58841842082102),(540,p 0xdaa52924473986922106),(541,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step45038 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45039 : Forces 14 118 12 [1,3,11,10,0,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 10000 [(294,p 0x36d9aa48d520a9473131ca40c51862883142),(588,p 0xdb65a9229482649cc3c62902946),(589,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step45040 : Forces 14 118 12 [1,3,0,10,11,6,0,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step45041 : Forces 14 118 12 [1,3,0,10,0,6,11,9,8,0,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step45042 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83625 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83626 : Forces 14 118 13 [1,3,12,10,0,6,0,9,8,0,11,2,5] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83627 : Forces 14 118 13 [1,3,0,10,12,6,0,9,8,0,11,2,5] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step83628 : Forces 14 118 13 [1,3,0,10,0,6,12,9,8,0,11,2,5] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step83629 : Forces 14 118 13 [1,3,0,10,0,6,0,9,8,12,11,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45043 : Forces 14 118 12 [1,3,0,10,0,6,0,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step83625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83626⟩, True.intro⟩, step83627⟩, True.intro⟩, step83628⟩, True.intro⟩, True.intro⟩, step83629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24220 : Forces 14 118 11 [1,3,0,10,0,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step45038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45039⟩, True.intro⟩, step45040⟩, True.intro⟩, step45041⟩, True.intro⟩, True.intro⟩, step45042⟩, step45043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24221 : Forces 14 118 11 [1,3,0,0,10,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24222 : Forces 14 118 11 [1,3,0,0,0,6,10,9,8,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24223 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,10,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(263,p 0x366ad431692649cc3cd24418820c2),(264,p 0x1b356a2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24224 : Forces 14 118 11 [1,3,0,0,0,6,0,9,8,0,10,2,5] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step12897 : Forces 14 118 10 [1,3,0,0,0,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step24218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24219⟩, step24220⟩, step24221⟩, True.intro⟩, step24222⟩, True.intro⟩, True.intro⟩, step24223⟩, step24224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12898 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,9,0,2,5] [] Required := by
  refine priced 33 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50c5a4aa641cc3cd24418820c2),(1,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12899 : Forces 14 118 10 [1,3,0,0,0,6,0,0,8,0,9,2,5] [] Required := by
  refine priced 9999 [(37,p 0x6cd524daa49cc4cf34618830c2),(111,p 0x6cd524ca649cc44f34618830c2),(185,p 0x6cd524aa649cc44f2c518828c2),(741,p 0x6cc524aa641cc3cd24418820c2),(704,p 0xa52899e39cc3491c318818c2),(1074,p 0x111ce7162108)] ?_
  decide +kernel

theorem step6110 : Forces 14 118 9 [1,3,0,0,0,6,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step12892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12893⟩, step12894⟩, step12895⟩, True.intro⟩, step12896⟩, step12897⟩, True.intro⟩, step12898⟩, step12899⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
