import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18980 : Forces 13 101 8 [1,0,0,0,6,5,0,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step86262 : Forces 13 101 10 [1,7,0,0,6,5,0,4,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step147542 : Forces 13 101 11 [1,7,9,0,6,5,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147543 : Forces 13 101 11 [1,7,9,10,6,5,0,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step147544 : Forces 13 101 11 [1,7,9,0,6,5,10,4,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41842082102),(2,p 0xc98b5152928162106),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step147545 : Forces 13 101 11 [1,7,9,0,6,5,0,4,10,3,0,2] [] Required := by
  refine collision 0 3 7 10 17 ?_
  decide +kernel

theorem step424394 : Forces 13 101 15 [1,7,9,0,6,5,0,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step424395 : Forces 13 101 15 [1,7,9,14,6,5,0,4,0,3,10,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step424396 : Forces 13 101 15 [1,7,9,0,6,5,14,4,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a02908),(2,p 0x2108)] ?_
  decide +kernel

theorem step424397 : Forces 13 101 15 [1,7,9,0,6,5,0,4,14,3,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step387570 : Forces 13 101 14 [1,7,9,0,6,5,0,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424395⟩, True.intro⟩, True.intro⟩, step424396⟩, True.intro⟩, step424397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318601 : Forces 13 101 13 [1,7,9,0,6,5,0,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387570
  decide +kernel

theorem step225429 : Forces 13 101 12 [1,7,9,0,6,5,0,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318601
  decide +kernel

theorem step147546 : Forces 13 101 11 [1,7,9,0,6,5,0,4,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step225429
  decide +kernel

theorem step86263 : Forces 13 101 10 [1,7,9,0,6,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147543⟩, True.intro⟩, True.intro⟩, step147544⟩, True.intro⟩, step147545⟩, True.intro⟩, step147546⟩, True.intro⟩
  decide +kernel

theorem step86264 : Forces 13 101 10 [1,7,0,9,6,5,0,4,0,3,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step86265 : Forces 13 101 10 [1,7,0,0,6,5,9,4,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step86266 : Forces 13 101 10 [1,7,0,0,6,5,0,4,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step86267 : Forces 13 101 10 [1,7,0,0,6,5,0,4,0,3,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step41777 : Forces 13 101 9 [1,7,0,0,6,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step86262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86263⟩, step86264⟩, True.intro⟩, True.intro⟩, step86265⟩, True.intro⟩, step86266⟩, True.intro⟩, step86267⟩, True.intro⟩
  decide +kernel

theorem step18981 : Forces 13 101 8 [1,7,0,0,6,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41777
  decide +kernel

theorem step41778 : Forces 13 101 9 [1,0,7,0,6,5,0,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step147547 : Forces 13 101 11 [1,8,7,0,6,5,0,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step147548 : Forces 13 101 11 [1,8,7,10,6,5,0,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step147549 : Forces 13 101 11 [1,8,7,0,6,5,10,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step147550 : Forces 13 101 11 [1,8,7,0,6,5,0,4,10,3,0,2] [] Required := by
  refine priced 10003 [(469,p 0x19316a18b48c5a0a94730a39478c41862083102),(781,p 0x3262d431692241cc1ce51a2106),(391,p 0x64c5a82908)] ?_
  decide +kernel

theorem step147551 : Forces 13 101 11 [1,8,7,0,6,5,0,4,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step86268 : Forces 13 101 10 [1,8,7,0,6,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147548⟩, True.intro⟩, True.intro⟩, step147549⟩, True.intro⟩, step147550⟩, True.intro⟩, step147551⟩, True.intro⟩
  decide +kernel

theorem step41779 : Forces 13 101 9 [1,8,7,0,6,5,0,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step86268
  decide +kernel

theorem step41780 : Forces 13 101 9 [1,0,7,8,6,5,0,4,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41781 : Forces 13 101 9 [1,0,7,0,6,5,8,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41782 : Forces 13 101 9 [1,0,7,0,6,5,0,4,8,3,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step41783 : Forces 13 101 9 [1,0,7,0,6,5,0,4,0,3,8,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step18982 : Forces 13 101 8 [1,0,7,0,6,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41779⟩, True.intro⟩, step41780⟩, True.intro⟩, True.intro⟩, step41781⟩, True.intro⟩, step41782⟩, True.intro⟩, step41783⟩, True.intro⟩
  decide +kernel

theorem step18983 : Forces 13 101 8 [1,0,0,7,6,5,0,4,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18984 : Forces 13 101 8 [1,0,0,0,6,5,7,4,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step18985 : Forces 13 101 8 [1,0,0,0,6,5,0,4,7,3,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step18986 : Forces 13 101 8 [1,0,0,0,6,5,0,4,0,3,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step8737 : Forces 13 101 7 [1,0,0,0,6,5,0,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18981⟩, step18982⟩, step18983⟩, True.intro⟩, True.intro⟩, step18984⟩, True.intro⟩, step18985⟩, True.intro⟩, step18986⟩, True.intro⟩
  decide +kernel

theorem step8738 : Forces 13 101 7 [1,0,0,0,0,5,6,4,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8739 : Forces 13 101 7 [1,0,0,0,0,5,0,4,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c939889e5962882),(1,p 0x64c5a862d24c839879a4922082),(1,p 0x3262d444739869638e1882)] ?_
  decide +kernel

theorem step18987 : Forces 13 101 8 [1,0,0,0,0,5,0,4,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step18988 : Forces 13 101 8 [1,7,0,0,0,5,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step147552 : Forces 13 101 11 [1,0,7,0,0,5,0,4,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step147553 : Forces 13 101 11 [1,10,7,0,0,5,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step318602 : Forces 13 101 13 [1,0,7,10,0,5,0,4,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step424398 : Forces 13 101 15 [1,12,7,10,0,5,0,4,0,3,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step424399 : Forces 13 101 15 [1,12,7,10,14,5,0,4,0,3,6,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step424400 : Forces 13 101 15 [1,12,7,10,0,5,14,4,0,3,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step424401 : Forces 13 101 15 [1,12,7,10,0,5,0,4,14,3,6,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step387571 : Forces 13 101 14 [1,12,7,10,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step424398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424399⟩, True.intro⟩, step424400⟩, True.intro⟩, step424401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318603 : Forces 13 101 13 [1,12,7,10,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step387571
  decide +kernel

theorem step318604 : Forces 13 101 13 [1,0,7,10,12,5,0,4,0,3,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step318605 : Forces 13 101 13 [1,0,7,10,0,5,12,4,0,3,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step318606 : Forces 13 101 13 [1,0,7,10,0,5,0,4,12,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step225430 : Forces 13 101 12 [1,0,7,10,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step318602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318603⟩, True.intro⟩, True.intro⟩, step318604⟩, True.intro⟩, step318605⟩, True.intro⟩, step318606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147554 : Forces 13 101 11 [1,0,7,10,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225430
  decide +kernel

theorem step147555 : Forces 13 101 11 [1,0,7,0,10,5,0,4,0,3,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e610728d1883122082),(834,p 0x5494a0890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step147556 : Forces 13 101 11 [1,0,7,0,0,5,10,4,0,3,6,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940b49c524c44f1883122082),(864,p 0xb10840a1082)] ?_
  decide +kernel

theorem step147557 : Forces 13 101 11 [1,0,7,0,0,5,0,4,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step86269 : Forces 13 101 10 [1,0,7,0,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step147552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147553⟩, True.intro⟩, step147554⟩, step147555⟩, True.intro⟩, step147556⟩, True.intro⟩, step147557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41784 : Forces 13 101 9 [1,0,7,0,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step86269
  decide +kernel

theorem step18989 : Forces 13 101 8 [1,0,7,0,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41784
  decide +kernel

theorem step147558 : Forces 13 101 11 [1,0,0,7,0,5,0,4,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step147559 : Forces 13 101 11 [1,10,0,7,0,5,0,4,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step318607 : Forces 13 101 13 [1,0,10,7,0,5,0,4,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step424402 : Forces 13 101 15 [1,12,10,7,0,5,0,4,0,3,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step424403 : Forces 13 101 15 [1,12,10,7,14,5,0,4,0,3,6,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step424404 : Forces 13 101 15 [1,12,10,7,0,5,14,4,0,3,6,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step424405 : Forces 13 101 15 [1,12,10,7,0,5,0,4,14,3,6,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step387572 : Forces 13 101 14 [1,12,10,7,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step424402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424403⟩, True.intro⟩, step424404⟩, True.intro⟩, step424405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318608 : Forces 13 101 13 [1,12,10,7,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step387572
  decide +kernel

theorem step318609 : Forces 13 101 13 [1,0,10,7,12,5,0,4,0,3,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step318610 : Forces 13 101 13 [1,0,10,7,0,5,12,4,0,3,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step318611 : Forces 13 101 13 [1,0,10,7,0,5,0,4,12,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step225431 : Forces 13 101 12 [1,0,10,7,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step318607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318608⟩, True.intro⟩, True.intro⟩, step318609⟩, True.intro⟩, step318610⟩, True.intro⟩, step318611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147560 : Forces 13 101 11 [1,0,10,7,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225431
  decide +kernel

theorem step147561 : Forces 13 101 11 [1,0,0,7,10,5,0,4,0,3,6,2] [] Required := by
  refine priced 9999 [(1111,p 0xc98941120e61072873906922082),(370,p 0x2a4a5044839838a1082),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step147562 : Forces 13 101 11 [1,0,0,7,0,5,10,4,0,3,6,2] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c4482906922082),(434,p 0x4a5234529048a1082),(1957,p 0x38a1082)] ?_
  decide +kernel

theorem step147563 : Forces 13 101 11 [1,0,0,7,0,5,0,4,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step86270 : Forces 13 101 10 [1,0,0,7,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step147558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147559⟩, step147560⟩, True.intro⟩, step147561⟩, True.intro⟩, step147562⟩, True.intro⟩, step147563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41785 : Forces 13 101 9 [1,0,0,7,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step86270
  decide +kernel

theorem step18990 : Forces 13 101 8 [1,0,0,7,0,5,0,4,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41785
  decide +kernel

theorem step18991 : Forces 13 101 8 [1,0,0,0,7,5,0,4,0,3,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step18992 : Forces 13 101 8 [1,0,0,0,0,5,7,4,0,3,6,2] [] Required := by
  refine collision 6 8 9 12 11 ?_
  decide +kernel

theorem step18993 : Forces 13 101 8 [1,0,0,0,0,5,0,4,7,3,6,2] [] Required := by
  refine collision 7 9 9 12 11 ?_
  decide +kernel

theorem step8740 : Forces 13 101 7 [1,0,0,0,0,5,0,4,0,3,6,2] [] Required := by
  refine splitGap ?_ step18987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18988⟩, step18989⟩, step18990⟩, step18991⟩, True.intro⟩, step18992⟩, True.intro⟩, step18993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
