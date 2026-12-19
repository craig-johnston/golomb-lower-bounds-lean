import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7004 : Forces 13 101 7 [1,0,3,0,0,5,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step34165 : Forces 13 101 9 [1,6,3,0,0,5,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step34166 : Forces 13 101 9 [1,6,3,8,0,5,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step34167 : Forces 13 101 9 [1,6,3,0,8,5,0,4,0,0,0,2] [] Required := by
  refine priced 9998 [(526,p 0x65964c4a0a92730939478c41862083102),(263,p 0x65954a4a0990730839468a41852082902),(790,p 0x32a92948739c2108),(1579,p 0x195494a439ce),(1053,p 0x5294)] ?_
  decide +kernel

theorem step34168 : Forces 13 101 9 [1,6,3,0,0,5,8,4,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32caa525025272258841842082102),(1,p 0x6554c94a06922106),(1,p 0x6552529162108),(1,p 0x5294)] ?_
  decide +kernel

theorem step34169 : Forces 13 101 9 [1,6,3,0,0,5,0,4,8,0,0,2] [] Required := by
  refine priced 10003 [(213,p 0x659314918a41528e62668c41852082902),(532,p 0x659314918a41524e62268c41852082902),(106,p 0x659294914a41120e61a48841842082102),(319,p 0x3252944473986922106),(1490,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step34170 : Forces 13 101 9 [1,6,3,0,0,5,0,4,0,8,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98941524e62268c41862083102),(294,p 0x64c5a8a92941120e61a48841842082102),(883,p 0x19316a2a4a504483986922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step34171 : Forces 13 101 9 [1,6,3,0,0,5,0,4,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step15183 : Forces 13 101 8 [1,6,3,0,0,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step34165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34166⟩, step34167⟩, True.intro⟩, step34168⟩, True.intro⟩, step34169⟩, step34170⟩, step34171⟩, True.intro⟩
  decide +kernel

theorem step7005 : Forces 13 101 7 [1,6,3,0,0,5,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15183
  decide +kernel

theorem step7006 : Forces 13 101 7 [1,0,3,6,0,5,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step15184 : Forces 13 101 8 [1,0,3,0,6,5,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step15185 : Forces 13 101 8 [1,7,3,0,6,5,0,4,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15186 : Forces 13 101 8 [1,0,3,7,6,5,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step15187 : Forces 13 101 8 [1,0,3,0,6,5,7,4,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step15188 : Forces 13 101 8 [1,0,3,0,6,5,0,4,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step34172 : Forces 13 101 9 [1,0,3,0,6,5,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34173 : Forces 13 101 9 [1,8,3,0,6,5,0,4,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step34174 : Forces 13 101 9 [1,0,3,8,6,5,0,4,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34175 : Forces 13 101 9 [1,0,3,0,6,5,8,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step34176 : Forces 13 101 9 [1,0,3,0,6,5,0,4,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step73258 : Forces 13 101 10 [1,0,3,0,6,5,0,4,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73259 : Forces 13 101 10 [1,9,3,0,6,5,0,4,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73260 : Forces 13 101 10 [1,0,3,9,6,5,0,4,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step73261 : Forces 13 101 10 [1,0,3,0,6,5,9,4,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step73262 : Forces 13 101 10 [1,0,3,0,6,5,0,4,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34177 : Forces 13 101 9 [1,0,3,0,6,5,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step73258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73259⟩, True.intro⟩, step73260⟩, True.intro⟩, True.intro⟩, step73261⟩, True.intro⟩, step73262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15189 : Forces 13 101 8 [1,0,3,0,6,5,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step34172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34173⟩, True.intro⟩, step34174⟩, True.intro⟩, True.intro⟩, step34175⟩, True.intro⟩, step34176⟩, True.intro⟩, step34177⟩, True.intro⟩
  decide +kernel

theorem step34178 : Forces 13 101 9 [1,0,3,0,6,5,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step34179 : Forces 13 101 9 [1,8,3,0,6,5,0,4,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34180 : Forces 13 101 9 [1,0,3,8,6,5,0,4,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step34181 : Forces 13 101 9 [1,0,3,0,6,5,8,4,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step34182 : Forces 13 101 9 [1,0,3,0,6,5,0,4,8,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132733 : Forces 13 101 11 [1,0,3,0,6,5,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132734 : Forces 13 101 11 [1,10,3,0,6,5,0,4,0,8,7,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step132735 : Forces 13 101 11 [1,0,3,10,6,5,0,4,0,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step132736 : Forces 13 101 11 [1,0,3,0,6,5,10,4,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step132737 : Forces 13 101 11 [1,0,3,0,6,5,0,4,10,8,7,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73263 : Forces 13 101 10 [1,0,3,0,6,5,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step132733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132734⟩, True.intro⟩, step132735⟩, True.intro⟩, True.intro⟩, step132736⟩, True.intro⟩, step132737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34183 : Forces 13 101 9 [1,0,3,0,6,5,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step73263
  decide +kernel

theorem step15190 : Forces 13 101 8 [1,0,3,0,6,5,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step34178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34179⟩, True.intro⟩, step34180⟩, True.intro⟩, True.intro⟩, step34181⟩, True.intro⟩, step34182⟩, step34183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7007 : Forces 13 101 7 [1,0,3,0,6,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step15184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15185⟩, True.intro⟩, step15186⟩, True.intro⟩, True.intro⟩, step15187⟩, True.intro⟩, step15188⟩, step15189⟩, step15190⟩, True.intro⟩
  decide +kernel

theorem step7008 : Forces 13 101 7 [1,0,3,0,0,5,6,4,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7009 : Forces 13 101 7 [1,0,3,0,0,5,0,4,6,0,0,2] [] Required := by
  refine priced 10004 [(132,p 0xcb2629231482a51cc4cd18831a3082),(921,p 0xcb2629231482649cc44d1883122082),(131,p 0x19294a2649cc34910830e1882),(132,p 0x19294a2239cc2c910830e1882),(526,p 0x18b58b10840e1882)] ?_
  decide +kernel

theorem step15191 : Forces 13 101 8 [1,0,3,0,0,5,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73264 : Forces 13 101 10 [1,7,3,0,0,5,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step73265 : Forces 13 101 10 [1,7,3,9,0,5,0,4,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step73266 : Forces 13 101 10 [1,7,3,0,9,5,0,4,0,6,0,2] [] Required := by
  refine priced 3334 [(199,p 0x3262d464c4a0a92730839468c41862083102),(25,p 0x3262d454a4a0890730839468c41852082902),(348,p 0x64c5a8a92941120e6122106),(249,p 0x5ad6)] ?_
  decide +kernel

theorem step73267 : Forces 13 101 10 [1,7,3,0,0,5,9,4,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025271e58841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step73268 : Forces 13 101 10 [1,7,3,0,0,5,0,4,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step73269 : Forces 13 101 10 [1,7,3,0,0,5,0,4,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34184 : Forces 13 101 9 [1,7,3,0,0,5,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step73264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73265⟩, step73266⟩, True.intro⟩, step73267⟩, True.intro⟩, step73268⟩, True.intro⟩, step73269⟩, True.intro⟩
  decide +kernel

theorem step15192 : Forces 13 101 8 [1,7,3,0,0,5,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step34184
  decide +kernel

theorem step15193 : Forces 13 101 8 [1,0,3,7,0,5,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step34185 : Forces 13 101 9 [1,0,3,0,7,5,0,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step34186 : Forces 13 101 9 [1,8,3,0,7,5,0,4,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34187 : Forces 13 101 9 [1,0,3,8,7,5,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step34188 : Forces 13 101 9 [1,0,3,0,7,5,8,4,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step34189 : Forces 13 101 9 [1,0,3,0,7,5,0,4,8,6,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step73270 : Forces 13 101 10 [1,0,3,0,7,5,0,4,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step73271 : Forces 13 101 10 [1,9,3,0,7,5,0,4,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step73272 : Forces 13 101 10 [1,0,3,9,7,5,0,4,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step73273 : Forces 13 101 10 [1,0,3,0,7,5,9,4,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step73274 : Forces 13 101 10 [1,0,3,0,7,5,0,4,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step34190 : Forces 13 101 9 [1,0,3,0,7,5,0,4,0,6,8,2] [] Required := by
  refine splitGap ?_ step73270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73271⟩, True.intro⟩, step73272⟩, True.intro⟩, True.intro⟩, step73273⟩, True.intro⟩, step73274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15194 : Forces 13 101 8 [1,0,3,0,7,5,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step34185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34186⟩, True.intro⟩, step34187⟩, True.intro⟩, True.intro⟩, step34188⟩, True.intro⟩, step34189⟩, True.intro⟩, step34190⟩, True.intro⟩
  decide +kernel

theorem step15195 : Forces 13 101 8 [1,0,3,0,0,5,7,4,0,6,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15196 : Forces 13 101 8 [1,0,3,0,0,5,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step34191 : Forces 13 101 9 [1,0,3,0,0,5,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step34192 : Forces 13 101 9 [1,8,3,0,0,5,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34193 : Forces 13 101 9 [1,0,3,8,0,5,0,4,0,6,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step34194 : Forces 13 101 9 [1,0,3,0,8,5,0,4,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34195 : Forces 13 101 9 [1,0,3,0,0,5,8,4,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34196 : Forces 13 101 9 [1,0,3,0,0,5,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step15197 : Forces 13 101 8 [1,0,3,0,0,5,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step34191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34192⟩, True.intro⟩, step34193⟩, step34194⟩, True.intro⟩, step34195⟩, True.intro⟩, step34196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7010 : Forces 13 101 7 [1,0,3,0,0,5,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step15191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15192⟩, True.intro⟩, step15193⟩, step15194⟩, True.intro⟩, step15195⟩, True.intro⟩, step15196⟩, True.intro⟩, step15197⟩, True.intro⟩
  decide +kernel

theorem step15198 : Forces 13 101 8 [1,0,3,0,0,5,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step15199 : Forces 13 101 8 [1,7,3,0,0,5,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15200 : Forces 13 101 8 [1,0,3,7,0,5,0,4,0,0,6,2] [] Required := by
  refine priced 10002 [(1042,p 0x32c94941324e61e314818a3122082),(416,p 0x32a92941120e61a314814a3122082),(209,p 0x194c94a0890730d14a4122082),(208,p 0xa52839ce)] ?_
  decide +kernel

theorem step73275 : Forces 13 101 10 [1,0,3,0,7,5,0,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73276 : Forces 13 101 10 [1,9,3,0,7,5,0,4,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73277 : Forces 13 101 10 [1,0,3,9,7,5,0,4,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73278 : Forces 13 101 10 [1,0,3,0,7,5,9,4,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73279 : Forces 13 101 10 [1,0,3,0,7,5,0,4,9,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step132738 : Forces 13 101 11 [1,0,3,0,7,5,0,4,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step446421 : Forces 13 101 17 [1,10,3,0,7,5,0,4,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step446422 : Forces 13 101 17 [1,10,3,16,7,5,0,4,0,9,6,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step446423 : Forces 13 101 17 [1,10,3,0,7,5,16,4,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step446424 : Forces 13 101 17 [1,10,3,0,7,5,0,4,16,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x990730839468c41852082902),(3,p 0x39ce)] ?_
  decide +kernel

theorem step438133 : Forces 13 101 16 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step446421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446422⟩, True.intro⟩, True.intro⟩, step446423⟩, True.intro⟩, step446424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417474 : Forces 13 101 15 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438133
  decide +kernel

theorem step376100 : Forces 13 101 14 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine advance 0 3 ?_ step417474
  decide +kernel

theorem step301452 : Forces 13 101 13 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine advance 1 3 ?_ step376100
  decide +kernel

theorem step209136 : Forces 13 101 12 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step301452
  decide +kernel

theorem step132739 : Forces 13 101 11 [1,10,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine advance 0 2 ?_ step209136
  decide +kernel

theorem step132740 : Forces 13 101 11 [1,0,3,10,7,5,0,4,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step132741 : Forces 13 101 11 [1,0,3,0,7,5,10,4,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step132742 : Forces 13 101 11 [1,0,3,0,7,5,0,4,10,9,6,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73280 : Forces 13 101 10 [1,0,3,0,7,5,0,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step132738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132739⟩, True.intro⟩, step132740⟩, True.intro⟩, True.intro⟩, step132741⟩, True.intro⟩, step132742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34197 : Forces 13 101 9 [1,0,3,0,7,5,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step73275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73276⟩, True.intro⟩, step73277⟩, True.intro⟩, True.intro⟩, step73278⟩, True.intro⟩, step73279⟩, step73280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15201 : Forces 13 101 8 [1,0,3,0,7,5,0,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34197
  decide +kernel

theorem step15202 : Forces 13 101 8 [1,0,3,0,0,5,7,4,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step15203 : Forces 13 101 8 [1,0,3,0,0,5,0,4,7,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step73281 : Forces 13 101 10 [1,0,3,0,0,5,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73282 : Forces 13 101 10 [1,9,3,0,0,5,0,4,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73283 : Forces 13 101 10 [1,0,3,9,0,5,0,4,0,7,6,2] [] Required := by
  refine priced 10000 [(556,p 0xc98941320e622314818a3122082),(555,p 0xc94941120e61e314818a3122082),(833,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step132743 : Forces 13 101 11 [1,0,3,0,9,5,0,4,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132744 : Forces 13 101 11 [1,10,3,0,9,5,0,4,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132745 : Forces 13 101 11 [1,0,3,10,9,5,0,4,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step132746 : Forces 13 101 11 [1,0,3,0,9,5,10,4,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step132747 : Forces 13 101 11 [1,0,3,0,9,5,0,4,10,7,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step73284 : Forces 13 101 10 [1,0,3,0,9,5,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step132743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132744⟩, True.intro⟩, step132745⟩, True.intro⟩, True.intro⟩, step132746⟩, True.intro⟩, step132747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73285 : Forces 13 101 10 [1,0,3,0,0,5,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73286 : Forces 13 101 10 [1,0,3,0,0,5,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34198 : Forces 13 101 9 [1,0,3,0,0,5,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step73281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73282⟩, True.intro⟩, step73283⟩, step73284⟩, True.intro⟩, step73285⟩, True.intro⟩, step73286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15204 : Forces 13 101 8 [1,0,3,0,0,5,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34198
  decide +kernel

theorem step7011 : Forces 13 101 7 [1,0,3,0,0,5,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step15198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15199⟩, True.intro⟩, step15200⟩, step15201⟩, True.intro⟩, step15202⟩, True.intro⟩, step15203⟩, step15204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2828 : Forces 13 101 6 [1,0,3,0,0,5,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7005⟩, True.intro⟩, step7006⟩, step7007⟩, True.intro⟩, step7008⟩, True.intro⟩, step7009⟩, step7010⟩, step7011⟩, True.intro⟩
  decide +kernel

end Pure13L101
