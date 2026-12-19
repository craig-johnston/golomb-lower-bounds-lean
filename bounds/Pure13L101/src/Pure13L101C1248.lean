import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7769 : Forces 13 101 7 [1,0,0,0,5,3,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step78768 : Forces 13 101 10 [1,6,0,0,5,3,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step139044 : Forces 13 101 11 [1,6,9,0,5,3,0,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step139045 : Forces 13 101 11 [1,6,9,10,5,3,0,0,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step139046 : Forces 13 101 11 [1,6,9,0,5,3,10,0,0,4,0,2] [] Required := by
  refine priced 10003 [(413,p 0x3262d46592d0714830a41488e41872083902),(166,p 0x3262d4655250710830841478c41852082102),(1322,p 0x3262d45484202108)] ?_
  decide +kernel

theorem step216115 : Forces 13 101 12 [1,6,9,0,5,3,0,10,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216116 : Forces 13 101 12 [1,6,9,11,5,3,0,10,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step216117 : Forces 13 101 12 [1,6,9,0,5,3,11,10,0,4,0,2] [] Required := by
  refine priced 10000 [(476,p 0x19316a3262502d2714930a49488e41862083102),(1429,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step216118 : Forces 13 101 12 [1,6,9,0,5,3,0,10,11,4,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step216119 : Forces 13 101 12 [1,6,9,0,5,3,0,10,0,4,11,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step139047 : Forces 13 101 11 [1,6,9,0,5,3,0,10,0,4,0,2] [] Required := by
  refine splitGap ?_ step216115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216116⟩, True.intro⟩, True.intro⟩, step216117⟩, True.intro⟩, step216118⟩, True.intro⟩, step216119⟩, True.intro⟩
  decide +kernel

theorem step139048 : Forces 13 101 11 [1,6,9,0,5,3,0,0,10,4,0,2] [] Required := by
  refine priced 10002 [(385,p 0x3262d4316932a94730a39478e41862083102),(1153,p 0xc98b50c5a4aa239cc1ce51a2106)] ?_
  decide +kernel

theorem step139049 : Forces 13 101 11 [1,6,9,0,5,3,0,0,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step78769 : Forces 13 101 10 [1,6,9,0,5,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step139044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139045⟩, True.intro⟩, True.intro⟩, step139046⟩, step139047⟩, step139048⟩, True.intro⟩, step139049⟩, True.intro⟩
  decide +kernel

theorem step78770 : Forces 13 101 10 [1,6,0,9,5,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2a94730a39441c83c618830c2),(444,p 0x64c5a8cb2990730839439c834618830c2),(759,p 0x64c5a8aa278e730739418c6),(297,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step78771 : Forces 13 101 10 [1,6,0,0,5,3,9,0,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb2620e31061482913c718838c2),(238,p 0x3262d4655210710830f24318818c2),(238,p 0x3262d4551210710830f24318818c2),(238,p 0x3262d4551210710830d24318818c2),(596,p 0x64c5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step139050 : Forces 13 101 11 [1,6,0,0,5,3,0,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step216120 : Forces 13 101 12 [1,6,10,0,5,3,0,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216121 : Forces 13 101 12 [1,6,10,11,5,3,0,9,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step216122 : Forces 13 101 12 [1,6,10,0,5,3,11,9,0,4,0,2] [] Required := by
  refine priced 10000 [(476,p 0x19316a3262502d2714930a49488e41862083102),(1429,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step216123 : Forces 13 101 12 [1,6,10,0,5,3,0,9,11,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0x3262d43c73982108),(714,p 0x62d6)] ?_
  decide +kernel

theorem step216124 : Forces 13 101 12 [1,6,10,0,5,3,0,9,0,4,11,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139051 : Forces 13 101 11 [1,6,10,0,5,3,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step216120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216121⟩, True.intro⟩, True.intro⟩, step216122⟩, True.intro⟩, step216123⟩, True.intro⟩, step216124⟩, True.intro⟩
  decide +kernel

theorem step139052 : Forces 13 101 11 [1,6,0,10,5,3,0,9,0,4,0,2] [] Required := by
  refine priced 10005 [(680,p 0x3262d464c4a0a94730939441c83c618830c2),(97,p 0x19316a32625044839839ca34618830c2)] ?_
  decide +kernel

theorem step139053 : Forces 13 101 11 [1,6,0,0,5,3,10,9,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step139054 : Forces 13 101 11 [1,6,0,0,5,3,0,9,10,4,0,2] [] Required := by
  refine priced 10004 [(732,p 0x3262d4316918b41528e612728f34618830c2),(244,p 0xc98b51120e60e728b1c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step216125 : Forces 13 101 12 [1,6,0,0,5,3,0,9,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step380932 : Forces 13 101 14 [1,6,11,0,5,3,0,9,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380933 : Forces 13 101 14 [1,6,11,13,5,3,0,9,0,4,10,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step380934 : Forces 13 101 14 [1,6,11,0,5,3,13,9,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step380935 : Forces 13 101 14 [1,6,11,0,5,3,0,9,13,4,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step308919 : Forces 13 101 13 [1,6,11,0,5,3,0,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step380932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380933⟩, True.intro⟩, True.intro⟩, step380934⟩, True.intro⟩, step380935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216126 : Forces 13 101 12 [1,6,11,0,5,3,0,9,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308919
  decide +kernel

theorem step216127 : Forces 13 101 12 [1,6,0,11,5,3,0,9,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step216128 : Forces 13 101 12 [1,6,0,0,5,3,11,9,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step216129 : Forces 13 101 12 [1,6,0,0,5,3,0,9,11,4,10,2] [] Required := by
  refine priced 10000 [(1429,p 0x111ce60e728d24318818c2),(1428,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step139055 : Forces 13 101 11 [1,6,0,0,5,3,0,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step216125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216126⟩, step216127⟩, True.intro⟩, True.intro⟩, step216128⟩, True.intro⟩, step216129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78772 : Forces 13 101 10 [1,6,0,0,5,3,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step139050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139051⟩, step139052⟩, True.intro⟩, True.intro⟩, step139053⟩, True.intro⟩, step139054⟩, True.intro⟩, step139055⟩, True.intro⟩
  decide +kernel

theorem step78773 : Forces 13 101 10 [1,6,0,0,5,3,0,0,9,4,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a862d265528e614728f3c618830c2),(625,p 0x64c5a862d255120e60e728d2c318818c2),(1,p 0x64c5a862d255120e60e728d24318818c2),(624,p 0x64c5a862d25511ce60e728d24318818c2)] ?_
  decide +kernel

theorem step139056 : Forces 13 101 11 [1,6,0,0,5,3,0,0,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step139057 : Forces 13 101 11 [1,6,10,0,5,3,0,0,0,4,9,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step139058 : Forces 13 101 11 [1,6,0,10,5,3,0,0,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139059 : Forces 13 101 11 [1,6,0,0,5,3,10,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step308920 : Forces 13 101 13 [1,6,0,0,5,3,0,10,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step308921 : Forces 13 101 13 [1,6,12,0,5,3,0,10,0,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x52523c73983108),(1,p 0x52523c73982108)] ?_
  decide +kernel

theorem step308922 : Forces 13 101 13 [1,6,0,12,5,3,0,10,0,4,9,2] [] Required := by
  refine priced 9999 [(526,p 0x64c4a0990730839439c834618830c2),(527,p 0x52523c739839ca1c318818c2),(2105,p 0x52523c739818c6)] ?_
  decide +kernel

theorem step308923 : Forces 13 101 13 [1,6,0,0,5,3,12,10,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308924 : Forces 13 101 13 [1,6,0,0,5,3,0,10,12,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step216130 : Forces 13 101 12 [1,6,0,0,5,3,0,10,0,4,9,2] [] Required := by
  refine splitGap ?_ step308920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308921⟩, step308922⟩, True.intro⟩, True.intro⟩, step308923⟩, True.intro⟩, step308924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139060 : Forces 13 101 11 [1,6,0,0,5,3,0,10,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step216130
  decide +kernel

theorem step139061 : Forces 13 101 11 [1,6,0,0,5,3,0,0,10,4,9,2] [] Required := by
  refine priced 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step78774 : Forces 13 101 10 [1,6,0,0,5,3,0,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step139056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139057⟩, step139058⟩, True.intro⟩, True.intro⟩, step139059⟩, step139060⟩, step139061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37426 : Forces 13 101 9 [1,6,0,0,5,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78769⟩, step78770⟩, True.intro⟩, True.intro⟩, step78771⟩, step78772⟩, step78773⟩, True.intro⟩, step78774⟩, True.intro⟩
  decide +kernel

theorem step16795 : Forces 13 101 8 [1,6,0,0,5,3,0,0,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step37426
  decide +kernel

theorem step7770 : Forces 13 101 7 [1,6,0,0,5,3,0,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16795
  decide +kernel

theorem step16796 : Forces 13 101 8 [1,0,6,0,5,3,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16797 : Forces 13 101 8 [1,7,6,0,5,3,0,0,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16798 : Forces 13 101 8 [1,0,6,7,5,3,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16799 : Forces 13 101 8 [1,0,6,0,5,3,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step16800 : Forces 13 101 8 [1,0,6,0,5,3,0,7,0,4,0,2] [] Required := by
  refine priced 9998 [(263,p 0x64c5a8c98941528e612728f18831a3082),(921,p 0x64c5a8c94941120e610728d18830e1882),(263,p 0x64c5a8a94941120e60e728d10830e1882),(1316,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step16801 : Forces 13 101 8 [1,0,6,0,5,3,0,0,7,4,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16802 : Forces 13 101 8 [1,0,6,0,5,3,0,0,0,4,7,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step7771 : Forces 13 101 7 [1,0,6,0,5,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16797⟩, True.intro⟩, step16798⟩, True.intro⟩, True.intro⟩, step16799⟩, step16800⟩, step16801⟩, True.intro⟩, step16802⟩, True.intro⟩
  decide +kernel

theorem step7772 : Forces 13 101 7 [1,0,0,6,5,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step7773 : Forces 13 101 7 [1,0,0,0,5,3,6,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step16803 : Forces 13 101 8 [1,0,0,0,5,3,0,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step16804 : Forces 13 101 8 [1,7,0,0,5,3,0,6,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16805 : Forces 13 101 8 [1,0,7,0,5,3,0,6,0,4,0,2] [] Required := by
  refine priced 9998 [(263,p 0x64c5a8c98941528e612728f18831a3082),(921,p 0x64c5a8c94941120e610728d18830e1882),(263,p 0x64c5a8a94941120e60e728d10830e1882),(1316,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step16806 : Forces 13 101 8 [1,0,0,7,5,3,0,6,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16807 : Forces 13 101 8 [1,0,0,0,5,3,7,6,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8c98940b49c5a4c25252279a3082),(128,p 0x3262d464c4a05a4e2d262269a3082),(45,p 0x3262d464c4a0524e29261e69a3082),(21,p 0xc98b51931281e6922082),(157,p 0xc98b51931281a4922082),(160,p 0xc98b51929281a4922082),(602,p 0xc98b51729281a4922082),(21,p 0xc98b51729281a48e1882),(157,p 0xc98b51729281a38e1882),(20,p 0xc98b51725281a38e1882),(140,p 0x3262d42d291a38e1882),(206,p 0x3262d425291238e1882)] ?_
  decide +kernel

theorem step16808 : Forces 13 101 8 [1,0,0,0,5,3,0,6,7,4,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16809 : Forces 13 101 8 [1,0,0,0,5,3,0,6,0,4,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1931282241cc20e51a6922082),(1111,p 0x1729282241cc20e51a48e1882),(1111,p 0x1238a1082)] ?_
  decide +kernel

theorem step7774 : Forces 13 101 7 [1,0,0,0,5,3,0,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step16803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16804⟩, step16805⟩, step16806⟩, True.intro⟩, True.intro⟩, step16807⟩, True.intro⟩, step16808⟩, True.intro⟩, step16809⟩, True.intro⟩
  decide +kernel

theorem step7775 : Forces 13 101 7 [1,0,0,0,5,3,0,0,6,4,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7776 : Forces 13 101 7 [1,0,0,0,5,3,0,0,0,4,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step3038 : Forces 13 101 6 [1,0,0,0,5,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7770⟩, step7771⟩, step7772⟩, True.intro⟩, True.intro⟩, step7773⟩, step7774⟩, step7775⟩, True.intro⟩, step7776⟩, True.intro⟩
  decide +kernel

theorem step7777 : Forces 13 101 7 [1,0,0,0,0,3,5,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92838941889e5962882),(1,p 0x19316a32992838841879a4922082),(1,p 0xc98b5134c841c69638e1882)] ?_
  decide +kernel

theorem step78775 : Forces 13 101 10 [1,6,0,0,0,3,5,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step139062 : Forces 13 101 11 [1,6,9,0,0,3,5,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step139063 : Forces 13 101 11 [1,6,9,10,0,3,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step139064 : Forces 13 101 11 [1,6,9,0,10,3,5,0,0,4,0,2] [] Required := by
  refine priced 10003 [(413,p 0x3262d46592d0714830a41488e41872083902),(166,p 0x3262d4655250710830841478c41852082102),(1322,p 0x3262d45484202108)] ?_
  decide +kernel

theorem step139065 : Forces 13 101 11 [1,6,9,0,0,3,5,10,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step139066 : Forces 13 101 11 [1,6,9,0,0,3,5,0,10,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d431692a520e25061e78a41842082102),(1,p 0x3262d444841c7922106)] ?_
  decide +kernel

theorem step139067 : Forces 13 101 11 [1,6,9,0,0,3,5,0,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step78776 : Forces 13 101 10 [1,6,9,0,0,3,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step139062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139063⟩, step139064⟩, True.intro⟩, True.intro⟩, step139065⟩, step139066⟩, True.intro⟩, step139067⟩, True.intro⟩
  decide +kernel

theorem step139068 : Forces 13 101 11 [1,6,0,9,0,3,5,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139069 : Forces 13 101 11 [1,6,10,9,0,3,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step139070 : Forces 13 101 11 [1,6,0,9,10,3,5,0,0,4,0,2] [] Required := by
  refine priced 10001 [(909,p 0x19316a32a928388418420a24418820c2),(455,p 0xc98b5194c941c420c24418820c2),(454,p 0xc98b51544841c420c24318818c2)] ?_
  decide +kernel

theorem step139071 : Forces 13 101 11 [1,6,0,9,0,3,5,10,0,4,0,2] [] Required := by
  refine priced 9999 [(833,p 0x3262d464a4a0524e252622394824418820c2),(556,p 0x3262d429291e314824318818c2),(694,p 0xc98b50a4a4314a24318818c2)] ?_
  decide +kernel

theorem step139072 : Forces 13 101 11 [1,6,0,9,0,3,5,0,10,4,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step216131 : Forces 13 101 12 [1,6,0,9,0,3,5,0,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step216132 : Forces 13 101 12 [1,6,11,9,0,3,5,0,0,4,10,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e21061e3148),(1,p 0xaa2420e21061e2948),(1,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step216133 : Forces 13 101 12 [1,6,0,9,11,3,5,0,0,4,10,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step216134 : Forces 13 101 12 [1,6,0,9,0,3,5,11,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step216135 : Forces 13 101 12 [1,6,0,9,0,3,5,0,11,4,10,2] [] Required := by
  refine priced 10000 [(909,p 0x2a4a0e25061e394824418820c2),(455,p 0x264a0e21061e314824418820c2),(454,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step139073 : Forces 13 101 11 [1,6,0,9,0,3,5,0,0,4,10,2] [] Required := by
  refine splitGap ?_ step216131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216132⟩, True.intro⟩, step216133⟩, True.intro⟩, True.intro⟩, step216134⟩, step216135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78777 : Forces 13 101 10 [1,6,0,9,0,3,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step139068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139069⟩, True.intro⟩, step139070⟩, True.intro⟩, True.intro⟩, step139071⟩, step139072⟩, True.intro⟩, step139073⟩, True.intro⟩
  decide +kernel

theorem step78778 : Forces 13 101 10 [1,6,0,0,9,3,5,0,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb2620e31061482913c718838c2),(238,p 0x3262d4655210710830f24318818c2),(238,p 0x3262d4551210710830f24318818c2),(238,p 0x3262d4551210710830d24318818c2),(596,p 0x64c5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step78779 : Forces 13 101 10 [1,6,0,0,0,3,5,9,0,4,0,2] [] Required := by
  refine priced 10003 [(67,p 0x64c5a8c98940c49c624c55144718838c2),(133,p 0x64c5a8c98940c49c624c5513c618830c2),(67,p 0x64c5a8c98940c49c624c4d13c618830c2),(233,p 0x64c5a8c98940a49c524c44f24418820c2),(1233,p 0x64c5a852523c924318818c2)] ?_
  decide +kernel

theorem step78780 : Forces 13 101 10 [1,6,0,0,0,3,5,0,9,4,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(1,p 0x64c5a862d254941c420c3cf24418820c2),(1,p 0x19316a22420e3c91c318818c2)] ?_
  decide +kernel

theorem step139074 : Forces 13 101 11 [1,6,0,0,0,3,5,0,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step139075 : Forces 13 101 11 [1,6,10,0,0,3,5,0,0,4,9,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step308925 : Forces 13 101 13 [1,6,0,10,0,3,5,0,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308926 : Forces 13 101 13 [1,6,12,10,0,3,5,0,0,4,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xca6420e21061e3148),(1428,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step308927 : Forces 13 101 13 [1,6,0,10,12,3,5,0,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308928 : Forces 13 101 13 [1,6,0,10,0,3,5,12,0,4,9,2] [] Required := by
  refine priced 10001 [(1667,p 0xa4a4314a24318818c2),(3333,p 0x14948629418c6)] ?_
  decide +kernel

theorem step308929 : Forces 13 101 13 [1,6,0,10,0,3,5,0,12,4,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step216136 : Forces 13 101 12 [1,6,0,10,0,3,5,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step308925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308926⟩, True.intro⟩, step308927⟩, True.intro⟩, True.intro⟩, step308928⟩, step308929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139076 : Forces 13 101 11 [1,6,0,10,0,3,5,0,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step216136
  decide +kernel

theorem step139077 : Forces 13 101 11 [1,6,0,0,10,3,5,0,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139078 : Forces 13 101 11 [1,6,0,0,0,3,5,10,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step139079 : Forces 13 101 11 [1,6,0,0,0,3,5,0,10,4,9,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x26420e3cb24318818c2)] ?_
  decide +kernel

theorem step78781 : Forces 13 101 10 [1,6,0,0,0,3,5,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step139074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139075⟩, step139076⟩, step139077⟩, True.intro⟩, True.intro⟩, step139078⟩, step139079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37427 : Forces 13 101 9 [1,6,0,0,0,3,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78776⟩, step78777⟩, step78778⟩, True.intro⟩, True.intro⟩, step78779⟩, step78780⟩, True.intro⟩, step78781⟩, True.intro⟩
  decide +kernel

theorem step16810 : Forces 13 101 8 [1,6,0,0,0,3,5,0,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step37427
  decide +kernel

theorem step7778 : Forces 13 101 7 [1,6,0,0,0,3,5,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16810
  decide +kernel

theorem step7779 : Forces 13 101 7 [1,0,6,0,0,3,5,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step16811 : Forces 13 101 8 [1,0,0,6,0,3,5,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step16812 : Forces 13 101 8 [1,7,0,6,0,3,5,0,0,4,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step16813 : Forces 13 101 8 [1,0,7,6,0,3,5,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step16814 : Forces 13 101 8 [1,0,0,6,7,3,5,0,0,4,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step16815 : Forces 13 101 8 [1,0,0,6,0,3,5,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16816 : Forces 13 101 8 [1,0,0,6,0,3,5,0,7,4,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step16817 : Forces 13 101 8 [1,0,0,6,0,3,5,0,0,4,7,2] [] Required := by
  refine priced 5001 [(139,p 0x1964c41c620c44829079a3082),(347,p 0x1954841c420c3c72904922082),(139,p 0x194c841c420c3c72904922082),(278,p 0x842038a1082),(69,p 0x21080a1082)] ?_
  decide +kernel

theorem step7780 : Forces 13 101 7 [1,0,0,6,0,3,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step16811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16812⟩, step16813⟩, True.intro⟩, step16814⟩, True.intro⟩, True.intro⟩, step16815⟩, step16816⟩, True.intro⟩, step16817⟩, True.intro⟩
  decide +kernel

theorem step7781 : Forces 13 101 7 [1,0,0,0,6,3,5,0,0,4,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step7782 : Forces 13 101 7 [1,0,0,0,0,3,5,6,0,4,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7783 : Forces 13 101 7 [1,0,0,0,0,3,5,0,6,4,0,2] [] Required := by
  refine priced 10001 [(191,p 0xc98b50c5a4c98838c418aa279e3882),(319,p 0xc98b50c5a4a94838941879e4922082),(700,p 0xc98b50c5a4992838841879a4922082),(319,p 0x19316a16b48842079238e1882),(159,p 0xa1082)] ?_
  decide +kernel

theorem step7784 : Forces 13 101 7 [1,0,0,0,0,3,5,0,0,4,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3039 : Forces 13 101 6 [1,0,0,0,0,3,5,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step7777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7778⟩, step7779⟩, step7780⟩, step7781⟩, True.intro⟩, True.intro⟩, step7782⟩, step7783⟩, True.intro⟩, step7784⟩, True.intro⟩
  decide +kernel

end Pure13L101
