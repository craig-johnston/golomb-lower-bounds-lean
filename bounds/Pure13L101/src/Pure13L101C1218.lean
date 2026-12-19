import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7555 : Forces 13 101 7 [1,0,4,0,0,3,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step36888 : Forces 13 101 9 [1,6,4,0,0,3,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step36889 : Forces 13 101 9 [1,6,4,8,0,3,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36890 : Forces 13 101 9 [1,6,4,0,8,3,0,5,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step36891 : Forces 13 101 9 [1,6,4,0,0,3,8,5,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step77898 : Forces 13 101 10 [1,6,4,0,0,3,0,5,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step77899 : Forces 13 101 10 [1,6,4,9,0,3,0,5,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step77900 : Forces 13 101 10 [1,6,4,0,9,3,0,5,8,0,0,2] [] Required := by
  refine priced 10003 [(370,p 0x32c98a48c520a94730939478e41862083102),(371,p 0x32c98a48b520a92730939478c41862083102),(1111,p 0x64a52839ce)] ?_
  decide +kernel

theorem step77901 : Forces 13 101 10 [1,6,4,0,0,3,9,5,8,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x64a5286922106)] ?_
  decide +kernel

theorem step77902 : Forces 13 101 10 [1,6,4,0,0,3,0,5,8,9,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77903 : Forces 13 101 10 [1,6,4,0,0,3,0,5,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36892 : Forces 13 101 9 [1,6,4,0,0,3,0,5,8,0,0,2] [] Required := by
  refine splitGap ?_ step77898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77899⟩, step77900⟩, True.intro⟩, step77901⟩, True.intro⟩, True.intro⟩, step77902⟩, step77903⟩, True.intro⟩
  decide +kernel

theorem step77904 : Forces 13 101 10 [1,6,4,0,0,3,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77905 : Forces 13 101 10 [1,6,4,9,0,3,0,5,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77906 : Forces 13 101 10 [1,6,4,0,9,3,0,5,0,8,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d464c4a0a92730839478c41862083102),(715,p 0xc5ac4a523c73982108),(1428,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step77907 : Forces 13 101 10 [1,6,4,0,0,3,9,5,0,8,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step77908 : Forces 13 101 10 [1,6,4,0,0,3,0,5,9,8,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77909 : Forces 13 101 10 [1,6,4,0,0,3,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36893 : Forces 13 101 9 [1,6,4,0,0,3,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step77904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77905⟩, step77906⟩, True.intro⟩, step77907⟩, True.intro⟩, step77908⟩, True.intro⟩, step77909⟩, True.intro⟩
  decide +kernel

theorem step36894 : Forces 13 101 9 [1,6,4,0,0,3,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16505 : Forces 13 101 8 [1,6,4,0,0,3,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step36888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36889⟩, step36890⟩, True.intro⟩, step36891⟩, True.intro⟩, step36892⟩, step36893⟩, step36894⟩, True.intro⟩
  decide +kernel

theorem step7556 : Forces 13 101 7 [1,6,4,0,0,3,0,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16505
  decide +kernel

theorem step7557 : Forces 13 101 7 [1,0,4,6,0,3,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step16506 : Forces 13 101 8 [1,0,4,0,6,3,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step16507 : Forces 13 101 8 [1,7,4,0,6,3,0,5,0,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x65964c4a0a92730939488e41862083102),(1,p 0x65964c4a0a92730939468c41852082902),(2,p 0x6554c94a041ce),(6,p 0x325294)] ?_
  decide +kernel

theorem step16508 : Forces 13 101 8 [1,0,4,7,6,3,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step16509 : Forces 13 101 8 [1,0,4,0,6,3,7,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16510 : Forces 13 101 8 [1,0,4,0,6,3,0,5,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step36895 : Forces 13 101 9 [1,0,4,0,6,3,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36896 : Forces 13 101 9 [1,8,4,0,6,3,0,5,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36897 : Forces 13 101 9 [1,0,4,8,6,3,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36898 : Forces 13 101 9 [1,0,4,0,6,3,8,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36899 : Forces 13 101 9 [1,0,4,0,6,3,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step215374 : Forces 13 101 12 [1,0,4,0,6,3,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215375 : Forces 13 101 12 [1,11,4,0,6,3,0,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step215376 : Forces 13 101 12 [1,0,4,11,6,3,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215377 : Forces 13 101 12 [1,0,4,0,6,3,11,5,0,7,8,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step215378 : Forces 13 101 12 [1,0,4,0,6,3,0,5,11,7,8,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step138245 : Forces 13 101 11 [1,0,4,0,6,3,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step215374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215375⟩, True.intro⟩, step215376⟩, True.intro⟩, True.intro⟩, step215377⟩, True.intro⟩, step215378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77910 : Forces 13 101 10 [1,0,4,0,6,3,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138245
  decide +kernel

theorem step36900 : Forces 13 101 9 [1,0,4,0,6,3,0,5,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step77910
  decide +kernel

theorem step16511 : Forces 13 101 8 [1,0,4,0,6,3,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step36895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36896⟩, True.intro⟩, step36897⟩, True.intro⟩, True.intro⟩, step36898⟩, True.intro⟩, step36899⟩, True.intro⟩, step36900⟩, True.intro⟩
  decide +kernel

theorem step16512 : Forces 13 101 8 [1,0,4,0,6,3,0,5,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7558 : Forces 13 101 7 [1,0,4,0,6,3,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step16506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16507⟩, True.intro⟩, step16508⟩, True.intro⟩, True.intro⟩, step16509⟩, True.intro⟩, step16510⟩, step16511⟩, step16512⟩, True.intro⟩
  decide +kernel

theorem step7559 : Forces 13 101 7 [1,0,4,0,0,3,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7560 : Forces 13 101 7 [1,0,4,0,0,3,0,5,6,0,0,2] [] Required := by
  refine priced 10004 [(132,p 0xcb2629231482a51cc4cd18831a3082),(921,p 0xcb2629231482649cc44d1883122082),(131,p 0x19294a2649cc34910830e1882),(132,p 0x19294a2239cc2c910830e1882),(526,p 0x18b58b10840e1882)] ?_
  decide +kernel

theorem step16513 : Forces 13 101 8 [1,0,4,0,0,3,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step77911 : Forces 13 101 10 [1,7,4,0,0,3,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77912 : Forces 13 101 10 [1,7,4,9,0,3,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77913 : Forces 13 101 10 [1,7,4,0,9,3,0,5,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77914 : Forces 13 101 10 [1,7,4,0,0,3,9,5,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77915 : Forces 13 101 10 [1,7,4,0,0,3,0,5,9,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77916 : Forces 13 101 10 [1,7,4,0,0,3,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36901 : Forces 13 101 9 [1,7,4,0,0,3,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step77911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77912⟩, step77913⟩, True.intro⟩, step77914⟩, True.intro⟩, step77915⟩, True.intro⟩, step77916⟩, True.intro⟩
  decide +kernel

theorem step16514 : Forces 13 101 8 [1,7,4,0,0,3,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step36901
  decide +kernel

theorem step16515 : Forces 13 101 8 [1,0,4,7,0,3,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step36902 : Forces 13 101 9 [1,0,4,0,7,3,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36903 : Forces 13 101 9 [1,8,4,0,7,3,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464c4a0a94730939478c41862083102),(769,p 0xc5ac39ce),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step36904 : Forces 13 101 9 [1,0,4,8,7,3,0,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36905 : Forces 13 101 9 [1,0,4,0,7,3,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36906 : Forces 13 101 9 [1,0,4,0,7,3,0,5,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36907 : Forces 13 101 9 [1,0,4,0,7,3,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16516 : Forces 13 101 8 [1,0,4,0,7,3,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step36902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36903⟩, True.intro⟩, step36904⟩, True.intro⟩, True.intro⟩, step36905⟩, True.intro⟩, step36906⟩, True.intro⟩, step36907⟩, True.intro⟩
  decide +kernel

theorem step16517 : Forces 13 101 8 [1,0,4,0,0,3,7,5,0,6,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16518 : Forces 13 101 8 [1,0,4,0,0,3,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step36908 : Forces 13 101 9 [1,0,4,0,0,3,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step36909 : Forces 13 101 9 [1,8,4,0,0,3,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36910 : Forces 13 101 9 [1,0,4,8,0,3,0,5,0,6,7,2] [] Required := by
  refine priced 9998 [(409,p 0xc98941524e622394818a3122082),(636,p 0xc94941120e61e314818a3122082),(500,p 0x5494a0890730d14a4122082),(182,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step138246 : Forces 13 101 11 [1,0,4,0,8,3,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138247 : Forces 13 101 11 [1,10,4,0,8,3,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138248 : Forces 13 101 11 [1,0,4,10,8,3,0,5,0,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138249 : Forces 13 101 11 [1,0,4,0,8,3,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step138250 : Forces 13 101 11 [1,0,4,0,8,3,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step77917 : Forces 13 101 10 [1,0,4,0,8,3,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step138246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138247⟩, True.intro⟩, step138248⟩, True.intro⟩, True.intro⟩, step138249⟩, True.intro⟩, step138250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36911 : Forces 13 101 9 [1,0,4,0,8,3,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step77917
  decide +kernel

theorem step36912 : Forces 13 101 9 [1,0,4,0,0,3,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step36913 : Forces 13 101 9 [1,0,4,0,0,3,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step16519 : Forces 13 101 8 [1,0,4,0,0,3,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step36908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36909⟩, True.intro⟩, step36910⟩, step36911⟩, True.intro⟩, step36912⟩, True.intro⟩, step36913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7561 : Forces 13 101 7 [1,0,4,0,0,3,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16514⟩, True.intro⟩, step16515⟩, step16516⟩, True.intro⟩, step16517⟩, True.intro⟩, step16518⟩, True.intro⟩, step16519⟩, True.intro⟩
  decide +kernel

theorem step16520 : Forces 13 101 8 [1,0,4,0,0,3,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step16521 : Forces 13 101 8 [1,7,4,0,0,3,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16522 : Forces 13 101 8 [1,0,4,7,0,3,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(1042,p 0x32c94941324e61e314818a3122082),(416,p 0x32a92941120e61a314814a3122082),(209,p 0x194c94a0890730d14a4122082),(208,p 0xa52839ce)] ?_
  decide +kernel

theorem step77918 : Forces 13 101 10 [1,0,4,0,7,3,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step77919 : Forces 13 101 10 [1,9,4,0,7,3,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77920 : Forces 13 101 10 [1,0,4,9,7,3,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step77921 : Forces 13 101 10 [1,0,4,0,7,3,9,5,0,0,6,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step77922 : Forces 13 101 10 [1,0,4,0,7,3,0,5,9,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step215379 : Forces 13 101 12 [1,0,4,0,7,3,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215380 : Forces 13 101 12 [1,11,4,0,7,3,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step215381 : Forces 13 101 12 [1,0,4,11,7,3,0,5,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step215382 : Forces 13 101 12 [1,0,4,0,7,3,11,5,0,9,6,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step215383 : Forces 13 101 12 [1,0,4,0,7,3,0,5,11,9,6,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step138251 : Forces 13 101 11 [1,0,4,0,7,3,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step215379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215380⟩, True.intro⟩, step215381⟩, True.intro⟩, True.intro⟩, step215382⟩, True.intro⟩, step215383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77923 : Forces 13 101 10 [1,0,4,0,7,3,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step138251
  decide +kernel

theorem step36914 : Forces 13 101 9 [1,0,4,0,7,3,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step77918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77919⟩, True.intro⟩, step77920⟩, True.intro⟩, True.intro⟩, step77921⟩, True.intro⟩, step77922⟩, step77923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16523 : Forces 13 101 8 [1,0,4,0,7,3,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36914
  decide +kernel

theorem step16524 : Forces 13 101 8 [1,0,4,0,0,3,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step16525 : Forces 13 101 8 [1,0,4,0,0,3,0,5,7,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step77924 : Forces 13 101 10 [1,0,4,0,0,3,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step77925 : Forces 13 101 10 [1,9,4,0,0,3,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step77926 : Forces 13 101 10 [1,0,4,9,0,3,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step138252 : Forces 13 101 11 [1,0,4,0,9,3,0,5,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138253 : Forces 13 101 11 [1,10,4,0,9,3,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138254 : Forces 13 101 11 [1,0,4,10,9,3,0,5,0,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138255 : Forces 13 101 11 [1,0,4,0,9,3,10,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step138256 : Forces 13 101 11 [1,0,4,0,9,3,0,5,10,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step77927 : Forces 13 101 10 [1,0,4,0,9,3,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step138252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138253⟩, True.intro⟩, step138254⟩, True.intro⟩, True.intro⟩, step138255⟩, True.intro⟩, step138256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77928 : Forces 13 101 10 [1,0,4,0,0,3,9,5,0,7,6,2] [] Required := by
  refine priced 3335 [(139,p 0xc98940c49c624c4d120831a3082),(486,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step77929 : Forces 13 101 10 [1,0,4,0,0,3,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step36915 : Forces 13 101 9 [1,0,4,0,0,3,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step77924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77925⟩, True.intro⟩, step77926⟩, step77927⟩, True.intro⟩, step77928⟩, True.intro⟩, step77929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16526 : Forces 13 101 8 [1,0,4,0,0,3,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step36915
  decide +kernel

theorem step7562 : Forces 13 101 7 [1,0,4,0,0,3,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step16520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16521⟩, True.intro⟩, step16522⟩, step16523⟩, True.intro⟩, step16524⟩, True.intro⟩, step16525⟩, step16526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2985 : Forces 13 101 6 [1,0,4,0,0,3,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7556⟩, True.intro⟩, step7557⟩, step7558⟩, True.intro⟩, step7559⟩, True.intro⟩, step7560⟩, step7561⟩, step7562⟩, True.intro⟩
  decide +kernel

theorem step7563 : Forces 13 101 7 [1,0,4,0,0,3,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step7564 : Forces 13 101 7 [1,6,4,0,0,3,0,0,5,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step7565 : Forces 13 101 7 [1,0,4,6,0,3,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step16527 : Forces 13 101 8 [1,0,4,0,6,3,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step16528 : Forces 13 101 8 [1,7,4,0,6,3,0,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step16529 : Forces 13 101 8 [1,0,4,7,6,3,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step16530 : Forces 13 101 8 [1,0,4,0,6,3,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16531 : Forces 13 101 8 [1,0,4,0,6,3,0,7,5,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16532 : Forces 13 101 8 [1,0,4,0,6,3,0,0,5,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16533 : Forces 13 101 8 [1,0,4,0,6,3,0,0,5,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7566 : Forces 13 101 7 [1,0,4,0,6,3,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16528⟩, True.intro⟩, step16529⟩, True.intro⟩, True.intro⟩, step16530⟩, step16531⟩, True.intro⟩, step16532⟩, step16533⟩, True.intro⟩
  decide +kernel

theorem step16534 : Forces 13 101 8 [1,0,4,0,0,3,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step16535 : Forces 13 101 8 [1,7,4,0,0,3,6,0,5,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x6593149264a0e25061e68a41842082102),(715,p 0x6592949264a0e25061e58841842082102),(1428,p 0xcaa529221081a2108)] ?_
  decide +kernel

theorem step16536 : Forces 13 101 8 [1,0,4,7,0,3,6,0,5,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step16537 : Forces 13 101 8 [1,0,4,0,7,3,6,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16538 : Forces 13 101 8 [1,0,4,0,0,3,6,7,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262923cb1483122082),(1,p 0xcb252923cb14830e1882)] ?_
  decide +kernel

theorem step16539 : Forces 13 101 8 [1,0,4,0,0,3,6,0,5,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step16540 : Forces 13 101 8 [1,0,4,0,0,3,6,0,5,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7567 : Forces 13 101 7 [1,0,4,0,0,3,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16535⟩, True.intro⟩, step16536⟩, step16537⟩, True.intro⟩, True.intro⟩, step16538⟩, True.intro⟩, step16539⟩, step16540⟩, True.intro⟩
  decide +kernel

theorem step7568 : Forces 13 101 7 [1,0,4,0,0,3,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step7569 : Forces 13 101 7 [1,0,4,0,0,3,0,0,5,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step16541 : Forces 13 101 8 [1,0,4,0,0,3,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step16542 : Forces 13 101 8 [1,7,4,0,0,3,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16543 : Forces 13 101 8 [1,0,4,7,0,3,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x32629255324e61e314818a3122082),(833,p 0x32629255320e61e314818a3122082),(417,p 0x314a26890730d14a4122082),(416,p 0x2239ce)] ?_
  decide +kernel

theorem step77930 : Forces 13 101 10 [1,0,4,0,7,3,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step77931 : Forces 13 101 10 [1,9,4,0,7,3,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77932 : Forces 13 101 10 [1,0,4,9,7,3,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step215384 : Forces 13 101 12 [1,0,4,0,7,3,9,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step215385 : Forces 13 101 12 [1,11,4,0,7,3,9,0,5,0,6,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step215386 : Forces 13 101 12 [1,0,4,11,7,3,9,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step215387 : Forces 13 101 12 [1,0,4,0,7,3,9,11,5,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step215388 : Forces 13 101 12 [1,0,4,0,7,3,9,0,5,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step138257 : Forces 13 101 11 [1,0,4,0,7,3,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step215384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215385⟩, True.intro⟩, step215386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215387⟩, True.intro⟩, step215388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77933 : Forces 13 101 10 [1,0,4,0,7,3,9,0,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step138257
  decide +kernel

theorem step77934 : Forces 13 101 10 [1,0,4,0,7,3,0,9,5,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step77935 : Forces 13 101 10 [1,0,4,0,7,3,0,0,5,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36916 : Forces 13 101 9 [1,0,4,0,7,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step77930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77931⟩, True.intro⟩, step77932⟩, True.intro⟩, True.intro⟩, step77933⟩, step77934⟩, True.intro⟩, step77935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16544 : Forces 13 101 8 [1,0,4,0,7,3,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36916
  decide +kernel

theorem step77936 : Forces 13 101 10 [1,0,4,0,0,3,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step77937 : Forces 13 101 10 [1,9,4,0,0,3,7,0,5,0,6,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step77938 : Forces 13 101 10 [1,0,4,9,0,3,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step215389 : Forces 13 101 12 [1,0,4,0,9,3,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step215390 : Forces 13 101 12 [1,11,4,0,9,3,7,0,5,0,6,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step215391 : Forces 13 101 12 [1,0,4,11,9,3,7,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step215392 : Forces 13 101 12 [1,0,4,0,9,3,7,11,5,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step215393 : Forces 13 101 12 [1,0,4,0,9,3,7,0,5,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step138258 : Forces 13 101 11 [1,0,4,0,9,3,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step215389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215390⟩, True.intro⟩, step215391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215392⟩, True.intro⟩, step215393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77939 : Forces 13 101 10 [1,0,4,0,9,3,7,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step138258
  decide +kernel

theorem step77940 : Forces 13 101 10 [1,0,4,0,0,3,7,9,5,0,6,2] [] Required := by
  refine priced 10001 [(10,p 0xc98a48c520628e4cf1c83162882),(98,p 0x64c524529044f1c83162882),(188,p 0x64c524529044d1483122082),(532,p 0x64c524529044b1483122082),(99,p 0x325a9244b1483122082),(187,p 0x325a923cb1483122082),(346,p 0x325a923cb1483121882),(187,p 0x325a923cb1083121882),(20,p 0x62941ca50e1882),(118,p 0x14a50e1082)] ?_
  decide +kernel

theorem step77941 : Forces 13 101 10 [1,0,4,0,0,3,7,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step36917 : Forces 13 101 9 [1,0,4,0,0,3,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step77936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77937⟩, True.intro⟩, step77938⟩, step77939⟩, True.intro⟩, True.intro⟩, step77940⟩, True.intro⟩, step77941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16545 : Forces 13 101 8 [1,0,4,0,0,3,7,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36917
  decide +kernel

theorem step16546 : Forces 13 101 8 [1,0,4,0,0,3,0,7,5,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step16547 : Forces 13 101 8 [1,0,4,0,0,3,0,0,5,7,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step7570 : Forces 13 101 7 [1,0,4,0,0,3,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step16541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16542⟩, True.intro⟩, step16543⟩, step16544⟩, True.intro⟩, step16545⟩, step16546⟩, True.intro⟩, step16547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2986 : Forces 13 101 6 [1,0,4,0,0,3,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7564⟩, True.intro⟩, step7565⟩, step7566⟩, True.intro⟩, step7567⟩, step7568⟩, True.intro⟩, step7569⟩, step7570⟩, True.intro⟩
  decide +kernel

end Pure13L101
