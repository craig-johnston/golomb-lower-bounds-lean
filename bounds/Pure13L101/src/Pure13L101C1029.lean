import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6914 : Forces 13 101 7 [1,0,3,0,0,4,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step33880 : Forces 13 101 9 [1,6,3,0,0,4,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step33881 : Forces 13 101 9 [1,6,3,8,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step33882 : Forces 13 101 9 [1,6,3,0,8,4,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65964c4a0a92730939478c41862083102),(263,p 0x65954a4a0990730839468a41852082902),(790,p 0x32a92948739c2108),(1579,p 0x195494a439ce),(1053,p 0x5294)] ?_
  decide +kernel

theorem step33883 : Forces 13 101 9 [1,6,3,0,0,4,8,5,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32caa525025272258841842082102),(1,p 0x6554c94a06922106),(1,p 0x6552529162108),(1,p 0x5294)] ?_
  decide +kernel

theorem step33884 : Forces 13 101 9 [1,6,3,0,0,4,0,5,8,0,0,2] [] Required := by
  refine priced 10003 [(213,p 0x659314918a41528e62668c41852082902),(532,p 0x659314918a41524e62268c41852082902),(106,p 0x659294914a41120e61a48841842082102),(319,p 0x3252944473986922106),(1490,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step33885 : Forces 13 101 9 [1,6,3,0,0,4,0,5,0,8,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98941524e62268c41862083102),(294,p 0x64c5a8a92941120e61a48841842082102),(883,p 0x19316a2a4a504483986922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step33886 : Forces 13 101 9 [1,6,3,0,0,4,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14957 : Forces 13 101 8 [1,6,3,0,0,4,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step33880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33881⟩, step33882⟩, True.intro⟩, step33883⟩, True.intro⟩, step33884⟩, step33885⟩, step33886⟩, True.intro⟩
  decide +kernel

theorem step6915 : Forces 13 101 7 [1,6,3,0,0,4,0,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step14957
  decide +kernel

theorem step6916 : Forces 13 101 7 [1,0,3,6,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step14958 : Forces 13 101 8 [1,0,3,0,6,4,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step14959 : Forces 13 101 8 [1,7,3,0,6,4,0,5,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step14960 : Forces 13 101 8 [1,0,3,7,6,4,0,5,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step14961 : Forces 13 101 8 [1,0,3,0,6,4,7,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step14962 : Forces 13 101 8 [1,0,3,0,6,4,0,5,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step33887 : Forces 13 101 9 [1,0,3,0,6,4,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33888 : Forces 13 101 9 [1,8,3,0,6,4,0,5,0,7,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d464c4a0a92730939468c41862083102),(454,p 0x3262d454a4a0990730839468c41852082902),(2273,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step33889 : Forces 13 101 9 [1,0,3,8,6,4,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33890 : Forces 13 101 9 [1,0,3,0,6,4,8,5,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33891 : Forces 13 101 9 [1,0,3,0,6,4,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33892 : Forces 13 101 9 [1,0,3,0,6,4,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step14963 : Forces 13 101 8 [1,0,3,0,6,4,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step33887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33888⟩, True.intro⟩, step33889⟩, True.intro⟩, True.intro⟩, step33890⟩, True.intro⟩, step33891⟩, True.intro⟩, step33892⟩, True.intro⟩
  decide +kernel

theorem step33893 : Forces 13 101 9 [1,0,3,0,6,4,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step33894 : Forces 13 101 9 [1,8,3,0,6,4,0,5,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33895 : Forces 13 101 9 [1,0,3,8,6,4,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step33896 : Forces 13 101 9 [1,0,3,0,6,4,8,5,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step33897 : Forces 13 101 9 [1,0,3,0,6,4,0,5,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step208968 : Forces 13 101 12 [1,0,3,0,6,4,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208969 : Forces 13 101 12 [1,11,3,0,6,4,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step208970 : Forces 13 101 12 [1,0,3,11,6,4,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step208971 : Forces 13 101 12 [1,0,3,0,6,4,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step208972 : Forces 13 101 12 [1,0,3,0,6,4,0,5,11,8,7,2] [] Required := by
  refine priced 16 [(2,p 0x1320e610728d1883122082),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132526 : Forces 13 101 11 [1,0,3,0,6,4,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step208968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208969⟩, True.intro⟩, step208970⟩, True.intro⟩, True.intro⟩, step208971⟩, True.intro⟩, step208972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72933 : Forces 13 101 10 [1,0,3,0,6,4,0,5,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step132526
  decide +kernel

theorem step33898 : Forces 13 101 9 [1,0,3,0,6,4,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step72933
  decide +kernel

theorem step14964 : Forces 13 101 8 [1,0,3,0,6,4,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step33893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33894⟩, True.intro⟩, step33895⟩, True.intro⟩, True.intro⟩, step33896⟩, True.intro⟩, step33897⟩, step33898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6917 : Forces 13 101 7 [1,0,3,0,6,4,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step14958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14959⟩, True.intro⟩, step14960⟩, True.intro⟩, True.intro⟩, step14961⟩, True.intro⟩, step14962⟩, step14963⟩, step14964⟩, True.intro⟩
  decide +kernel

theorem step6918 : Forces 13 101 7 [1,0,3,0,0,4,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step6919 : Forces 13 101 7 [1,0,3,0,0,4,0,5,6,0,0,2] [] Required := by
  refine priced 10004 [(132,p 0xcb2629231482a51cc4cd18831a3082),(921,p 0xcb2629231482649cc44d1883122082),(131,p 0x19294a2649cc34910830e1882),(132,p 0x19294a2239cc2c910830e1882),(526,p 0x18b58b10840e1882)] ?_
  decide +kernel

theorem step14965 : Forces 13 101 8 [1,0,3,0,0,4,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step14966 : Forces 13 101 8 [1,7,3,0,0,4,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(521,p 0x64c5a8c98941524e62268c41862083102),(208,p 0x64c5a8a94941120e61e68a41842082102),(834,p 0x19316a2a4a504483986922106),(312,p 0x19316a2a4a504473986922106),(208,p 0xc5ac294a)] ?_
  decide +kernel

theorem step14967 : Forces 13 101 8 [1,0,3,7,0,4,0,5,0,6,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step33899 : Forces 13 101 9 [1,0,3,0,7,4,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33900 : Forces 13 101 9 [1,8,3,0,7,4,0,5,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step33901 : Forces 13 101 9 [1,0,3,8,7,4,0,5,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step33902 : Forces 13 101 9 [1,0,3,0,7,4,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33903 : Forces 13 101 9 [1,0,3,0,7,4,0,5,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step72934 : Forces 13 101 10 [1,0,3,0,7,4,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step72935 : Forces 13 101 10 [1,9,3,0,7,4,0,5,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72936 : Forces 13 101 10 [1,0,3,9,7,4,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step72937 : Forces 13 101 10 [1,0,3,0,7,4,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step72938 : Forces 13 101 10 [1,0,3,0,7,4,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33904 : Forces 13 101 9 [1,0,3,0,7,4,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step72934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72935⟩, True.intro⟩, step72936⟩, True.intro⟩, True.intro⟩, step72937⟩, True.intro⟩, step72938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14968 : Forces 13 101 8 [1,0,3,0,7,4,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33900⟩, True.intro⟩, step33901⟩, True.intro⟩, True.intro⟩, step33902⟩, True.intro⟩, step33903⟩, True.intro⟩, step33904⟩, True.intro⟩
  decide +kernel

theorem step14969 : Forces 13 101 8 [1,0,3,0,0,4,7,5,0,6,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step14970 : Forces 13 101 8 [1,0,3,0,0,4,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step33905 : Forces 13 101 9 [1,0,3,0,0,4,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step33906 : Forces 13 101 9 [1,8,3,0,0,4,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33907 : Forces 13 101 9 [1,0,3,8,0,4,0,5,0,6,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step132527 : Forces 13 101 11 [1,0,3,0,8,4,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132528 : Forces 13 101 11 [1,10,3,0,8,4,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132529 : Forces 13 101 11 [1,0,3,10,8,4,0,5,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step132530 : Forces 13 101 11 [1,0,3,0,8,4,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step132531 : Forces 13 101 11 [1,0,3,0,8,4,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step72939 : Forces 13 101 10 [1,0,3,0,8,4,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step132527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132528⟩, True.intro⟩, step132529⟩, True.intro⟩, True.intro⟩, step132530⟩, True.intro⟩, step132531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33908 : Forces 13 101 9 [1,0,3,0,8,4,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step72939
  decide +kernel

theorem step33909 : Forces 13 101 9 [1,0,3,0,0,4,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step33910 : Forces 13 101 9 [1,0,3,0,0,4,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step14971 : Forces 13 101 8 [1,0,3,0,0,4,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step33905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33906⟩, True.intro⟩, step33907⟩, step33908⟩, True.intro⟩, step33909⟩, True.intro⟩, step33910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6920 : Forces 13 101 7 [1,0,3,0,0,4,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step14965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14966⟩, True.intro⟩, step14967⟩, step14968⟩, True.intro⟩, step14969⟩, True.intro⟩, step14970⟩, True.intro⟩, step14971⟩, True.intro⟩
  decide +kernel

theorem step14972 : Forces 13 101 8 [1,0,3,0,0,4,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step14973 : Forces 13 101 8 [1,7,3,0,0,4,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14974 : Forces 13 101 8 [1,0,3,7,0,4,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(1042,p 0x32c94941324e61e314818a3122082),(416,p 0x32a92941120e61a314814a3122082),(209,p 0x194c94a0890730d14a4122082),(208,p 0xa52839ce)] ?_
  decide +kernel

theorem step72940 : Forces 13 101 10 [1,0,3,0,7,4,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step72941 : Forces 13 101 10 [1,9,3,0,7,4,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839478c41862083102),(2308,p 0x5494a439ce),(769,p 0xa52839ce)] ?_
  decide +kernel

theorem step72942 : Forces 13 101 10 [1,0,3,9,7,4,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step72943 : Forces 13 101 10 [1,0,3,0,7,4,9,5,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step72944 : Forces 13 101 10 [1,0,3,0,7,4,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step132532 : Forces 13 101 11 [1,0,3,0,7,4,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132533 : Forces 13 101 11 [1,10,3,0,7,4,0,5,0,9,6,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step132534 : Forces 13 101 11 [1,0,3,10,7,4,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step132535 : Forces 13 101 11 [1,0,3,0,7,4,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step132536 : Forces 13 101 11 [1,0,3,0,7,4,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72945 : Forces 13 101 10 [1,0,3,0,7,4,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step132532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132533⟩, True.intro⟩, step132534⟩, True.intro⟩, True.intro⟩, step132535⟩, True.intro⟩, step132536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33911 : Forces 13 101 9 [1,0,3,0,7,4,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step72940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72941⟩, True.intro⟩, step72942⟩, True.intro⟩, True.intro⟩, step72943⟩, True.intro⟩, step72944⟩, step72945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14975 : Forces 13 101 8 [1,0,3,0,7,4,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33911
  decide +kernel

theorem step14976 : Forces 13 101 8 [1,0,3,0,0,4,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step14977 : Forces 13 101 8 [1,0,3,0,0,4,0,5,7,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step72946 : Forces 13 101 10 [1,0,3,0,0,4,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step72947 : Forces 13 101 10 [1,9,3,0,0,4,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72948 : Forces 13 101 10 [1,0,3,9,0,4,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(556,p 0xc98941320e622314818a3122082),(555,p 0xc94941120e61e314818a3122082),(833,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step72949 : Forces 13 101 10 [1,0,3,0,9,4,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step72950 : Forces 13 101 10 [1,0,3,0,0,4,9,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step72951 : Forces 13 101 10 [1,0,3,0,0,4,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step33912 : Forces 13 101 9 [1,0,3,0,0,4,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step72946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72947⟩, True.intro⟩, step72948⟩, step72949⟩, True.intro⟩, step72950⟩, True.intro⟩, step72951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14978 : Forces 13 101 8 [1,0,3,0,0,4,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step33912
  decide +kernel

theorem step6921 : Forces 13 101 7 [1,0,3,0,0,4,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step14972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14973⟩, True.intro⟩, step14974⟩, step14975⟩, True.intro⟩, step14976⟩, True.intro⟩, step14977⟩, step14978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2811 : Forces 13 101 6 [1,0,3,0,0,4,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step6914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6915⟩, True.intro⟩, step6916⟩, step6917⟩, True.intro⟩, step6918⟩, True.intro⟩, step6919⟩, step6920⟩, step6921⟩, True.intro⟩
  decide +kernel

end Pure13L101
