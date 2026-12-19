import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33959 : Forces 13 101 9 [1,0,3,0,0,4,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step132556 : Forces 13 101 11 [1,8,3,0,0,4,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step132557 : Forces 13 101 11 [1,8,3,10,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1176,p 0x32a92941120e61a2948),(589,p 0xcaa4a50448398314a),(588,p 0xaa64a503c7398314a),(1176,p 0x2a992940739c314a),(589,p 0xa92948739c314a),(588,p 0x5494a4294a)] ?_
  decide +kernel

theorem step376028 : Forces 13 101 14 [1,8,3,0,10,4,0,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376029 : Forces 13 101 14 [1,8,3,13,10,4,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step376030 : Forces 13 101 14 [1,8,3,0,10,4,13,6,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x194c94a058a41842082102),(2500,p 0x6532528122106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step438041 : Forces 13 101 16 [1,8,3,0,10,4,0,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438042 : Forces 13 101 16 [1,8,3,15,10,4,0,6,13,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step438043 : Forces 13 101 16 [1,8,3,0,10,4,15,6,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step446367 : Forces 13 101 17 [1,8,3,0,10,4,0,6,13,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446368 : Forces 13 101 17 [1,8,3,16,10,4,0,6,13,15,5,2] [] Required := by
  refine collision 2 6 8 11 33 ?_
  decide +kernel

theorem step446369 : Forces 13 101 17 [1,8,3,0,10,4,16,6,13,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step438044 : Forces 13 101 16 [1,8,3,0,10,4,0,6,13,15,5,2] [] Required := by
  refine splitGap ?_ step446367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446368⟩, True.intro⟩, True.intro⟩, step446369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417391 : Forces 13 101 15 [1,8,3,0,10,4,0,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step438041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438042⟩, True.intro⟩, True.intro⟩, step438043⟩, True.intro⟩, True.intro⟩, step438044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376031 : Forces 13 101 14 [1,8,3,0,10,4,0,6,13,0,5,2] [] Required := by
  refine advance 4 6 ?_ step417391
  decide +kernel

theorem step376032 : Forces 13 101 14 [1,8,3,0,10,4,0,6,0,13,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0992730839468c41862083102),(4,p 0x99294111ce6122106)] ?_
  decide +kernel

theorem step301390 : Forces 13 101 13 [1,8,3,0,10,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step376028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376029⟩, True.intro⟩, True.intro⟩, step376030⟩, True.intro⟩, step376031⟩, step376032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209014 : Forces 13 101 12 [1,8,3,0,10,4,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301390
  decide +kernel

theorem step132558 : Forces 13 101 11 [1,8,3,0,10,4,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209014
  decide +kernel

theorem step132559 : Forces 13 101 11 [1,8,3,0,0,4,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1176,p 0x65525281a58841842082102),(589,p 0x65525281a48841842082102),(1764,p 0x55325281a2108),(589,p 0x5494a4314a),(588,p 0x5494a4294a)] ?_
  decide +kernel

theorem step376033 : Forces 13 101 14 [1,8,3,0,0,4,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376034 : Forces 13 101 14 [1,8,3,13,0,4,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step417392 : Forces 13 101 15 [1,8,3,0,13,4,0,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417393 : Forces 13 101 15 [1,8,3,14,13,4,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step417394 : Forces 13 101 15 [1,8,3,0,13,4,14,6,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x314a122106),(1,p 0x294a122106)] ?_
  decide +kernel

theorem step438045 : Forces 13 101 16 [1,8,3,0,13,4,0,6,10,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438046 : Forces 13 101 16 [1,8,3,15,13,4,0,6,10,14,5,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step438047 : Forces 13 101 16 [1,8,3,0,13,4,15,6,10,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417395 : Forces 13 101 15 [1,8,3,0,13,4,0,6,10,14,5,2] [] Required := by
  refine splitGap ?_ step438045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438046⟩, True.intro⟩, True.intro⟩, step438047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376035 : Forces 13 101 14 [1,8,3,0,13,4,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step417392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417393⟩, True.intro⟩, True.intro⟩, step417394⟩, True.intro⟩, True.intro⟩, step417395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376036 : Forces 13 101 14 [1,8,3,0,0,4,13,6,10,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0xa5286922106)] ?_
  decide +kernel

theorem step376037 : Forces 13 101 14 [1,8,3,0,0,4,0,6,10,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step301391 : Forces 13 101 13 [1,8,3,0,0,4,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step376033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376034⟩, step376035⟩, True.intro⟩, step376036⟩, True.intro⟩, True.intro⟩, step376037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209015 : Forces 13 101 12 [1,8,3,0,0,4,0,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301391
  decide +kernel

theorem step132560 : Forces 13 101 11 [1,8,3,0,0,4,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209015
  decide +kernel

theorem step132561 : Forces 13 101 11 [1,8,3,0,0,4,0,6,0,10,5,2] [] Required := by
  refine priced 11 [(1,p 0xa9294111ce61a58841842082102),(2,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step73011 : Forces 13 101 10 [1,8,3,0,0,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132557⟩, step132558⟩, True.intro⟩, step132559⟩, True.intro⟩, step132560⟩, step132561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33960 : Forces 13 101 9 [1,8,3,0,0,4,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73011
  decide +kernel

theorem step73012 : Forces 13 101 10 [1,0,3,8,0,4,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step73013 : Forces 13 101 10 [1,9,3,8,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step73014 : Forces 13 101 10 [1,0,3,8,9,4,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step73015 : Forces 13 101 10 [1,0,3,8,0,4,9,6,0,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0624e312626414820a31a3082),(312,p 0x1964a4a04a4e25261e314818a3122082),(312,p 0x32a92940d14a4122082),(313,p 0x32992940d14a4122082),(313,p 0xca64a5018a50e1882)] ?_
  decide +kernel

theorem step73016 : Forces 13 101 10 [1,0,3,8,0,4,0,6,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step73017 : Forces 13 101 10 [1,0,3,8,0,4,0,6,0,9,5,2] [] Required := by
  refine priced 16 [(2,p 0xc94941320e61e314818a3122082),(1,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step33961 : Forces 13 101 9 [1,0,3,8,0,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step73012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73013⟩, True.intro⟩, True.intro⟩, step73014⟩, True.intro⟩, step73015⟩, True.intro⟩, step73016⟩, step73017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73018 : Forces 13 101 10 [1,0,3,0,8,4,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73019 : Forces 13 101 10 [1,9,3,0,8,4,0,6,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73020 : Forces 13 101 10 [1,0,3,9,8,4,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73021 : Forces 13 101 10 [1,0,3,0,8,4,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step132562 : Forces 13 101 11 [1,0,3,0,8,4,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step132563 : Forces 13 101 11 [1,10,3,0,8,4,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step132564 : Forces 13 101 11 [1,0,3,10,8,4,0,6,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step132565 : Forces 13 101 11 [1,0,3,0,8,4,10,6,9,0,5,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a40d1883162882),(264,p 0x19314918a40d1883122082),(526,p 0x294a0e1882)] ?_
  decide +kernel

theorem step132566 : Forces 13 101 11 [1,0,3,0,8,4,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step73022 : Forces 13 101 10 [1,0,3,0,8,4,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step132562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132563⟩, True.intro⟩, step132564⟩, True.intro⟩, True.intro⟩, step132565⟩, True.intro⟩, True.intro⟩, step132566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132567 : Forces 13 101 11 [1,0,3,0,8,4,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132568 : Forces 13 101 11 [1,10,3,0,8,4,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step132569 : Forces 13 101 11 [1,0,3,10,8,4,0,6,0,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step132570 : Forces 13 101 11 [1,0,3,0,8,4,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step132571 : Forces 13 101 11 [1,0,3,0,8,4,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73023 : Forces 13 101 10 [1,0,3,0,8,4,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step132567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132568⟩, True.intro⟩, step132569⟩, True.intro⟩, True.intro⟩, step132570⟩, True.intro⟩, step132571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33962 : Forces 13 101 9 [1,0,3,0,8,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step73018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73019⟩, True.intro⟩, step73020⟩, True.intro⟩, True.intro⟩, step73021⟩, True.intro⟩, step73022⟩, step73023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33963 : Forces 13 101 9 [1,0,3,0,0,4,8,6,0,0,5,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step73024 : Forces 13 101 10 [1,0,3,0,0,4,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step209016 : Forces 13 101 12 [1,9,3,0,0,4,0,6,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step209017 : Forces 13 101 12 [1,9,3,11,0,4,0,6,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step446370 : Forces 13 101 17 [1,9,3,0,11,4,0,6,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446371 : Forces 13 101 17 [1,9,3,16,11,4,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step449791 : Forces 13 101 18 [1,9,3,0,11,4,16,6,8,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449792 : Forces 13 101 18 [1,9,3,17,11,4,16,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449793 : Forces 13 101 18 [1,9,3,0,11,4,16,6,8,17,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step446372 : Forces 13 101 17 [1,9,3,0,11,4,16,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step449791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449794 : Forces 13 101 18 [1,9,3,0,11,4,0,6,8,16,5,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449795 : Forces 13 101 18 [1,9,3,17,11,4,0,6,8,16,5,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step449796 : Forces 13 101 18 [1,9,3,0,11,4,17,6,8,16,5,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step446373 : Forces 13 101 17 [1,9,3,0,11,4,0,6,8,16,5,2] [] Required := by
  refine splitGap ?_ step449794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449795⟩, True.intro⟩, True.intro⟩, step449796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438048 : Forces 13 101 16 [1,9,3,0,11,4,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step446370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446371⟩, True.intro⟩, True.intro⟩, step446372⟩, True.intro⟩, True.intro⟩, step446373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417396 : Forces 13 101 15 [1,9,3,0,11,4,0,6,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438048
  decide +kernel

theorem step376038 : Forces 13 101 14 [1,9,3,0,11,4,0,6,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417396
  decide +kernel

theorem step301392 : Forces 13 101 13 [1,9,3,0,11,4,0,6,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376038
  decide +kernel

theorem step209018 : Forces 13 101 12 [1,9,3,0,11,4,0,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301392
  decide +kernel

theorem step209019 : Forces 13 101 12 [1,9,3,0,0,4,11,6,8,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0xa5286922106)] ?_
  decide +kernel

theorem step209020 : Forces 13 101 12 [1,9,3,0,0,4,0,6,8,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a48841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step132572 : Forces 13 101 11 [1,9,3,0,0,4,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step209016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209017⟩, step209018⟩, True.intro⟩, step209019⟩, True.intro⟩, True.intro⟩, step209020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73025 : Forces 13 101 10 [1,9,3,0,0,4,0,6,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132572
  decide +kernel

theorem step73026 : Forces 13 101 10 [1,0,3,9,0,4,0,6,8,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step73027 : Forces 13 101 10 [1,0,3,0,9,4,0,6,8,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73028 : Forces 13 101 10 [1,0,3,0,0,4,9,6,8,0,5,2] [] Required := by
  refine priced 10003 [(1047,p 0x64c5245a9044d1883122082),(232,p 0x3252923c910830e1882),(233,p 0x529434910830e1882),(232,p 0x52942c910830e1882),(233,p 0x14a50b10840e1882)] ?_
  decide +kernel

theorem step73029 : Forces 13 101 10 [1,0,3,0,0,4,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33964 : Forces 13 101 9 [1,0,3,0,0,4,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step73024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73025⟩, True.intro⟩, step73026⟩, step73027⟩, True.intro⟩, step73028⟩, True.intro⟩, True.intro⟩, step73029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73030 : Forces 13 101 10 [1,0,3,0,0,4,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73031 : Forces 13 101 10 [1,9,3,0,0,4,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73032 : Forces 13 101 10 [1,0,3,9,0,4,0,6,0,8,5,2] [] Required := by
  refine priced 16 [(2,p 0xc94941320e61e314818a3122082),(1,p 0x1325282241cc18a50e1882)] ?_
  decide +kernel

theorem step73033 : Forces 13 101 10 [1,0,3,0,9,4,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step73034 : Forces 13 101 10 [1,0,3,0,0,4,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step73035 : Forces 13 101 10 [1,0,3,0,0,4,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33965 : Forces 13 101 9 [1,0,3,0,0,4,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step73030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73031⟩, True.intro⟩, step73032⟩, step73033⟩, True.intro⟩, step73034⟩, True.intro⟩, step73035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15023 : Forces 13 101 8 [1,0,3,0,0,4,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33960⟩, True.intro⟩, step33961⟩, step33962⟩, True.intro⟩, step33963⟩, True.intro⟩, step33964⟩, step33965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6943 : Forces 13 101 7 [1,0,3,0,0,4,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15023
  decide +kernel

theorem step33966 : Forces 13 101 9 [1,0,3,0,0,4,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step132573 : Forces 13 101 11 [1,8,3,0,0,4,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step132574 : Forces 13 101 11 [1,8,3,10,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step376039 : Forces 13 101 14 [1,8,3,0,10,4,0,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376040 : Forces 13 101 14 [1,8,3,13,10,4,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step376041 : Forces 13 101 14 [1,8,3,0,10,4,13,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step438049 : Forces 13 101 16 [1,8,3,0,10,4,0,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438050 : Forces 13 101 16 [1,8,3,15,10,4,0,13,6,0,5,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step438051 : Forces 13 101 16 [1,8,3,0,10,4,15,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step438052 : Forces 13 101 16 [1,8,3,0,10,4,0,13,6,15,5,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step417397 : Forces 13 101 15 [1,8,3,0,10,4,0,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step438049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438050⟩, True.intro⟩, True.intro⟩, step438051⟩, True.intro⟩, True.intro⟩, step438052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376042 : Forces 13 101 14 [1,8,3,0,10,4,0,13,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step417397
  decide +kernel

theorem step376043 : Forces 13 101 14 [1,8,3,0,10,4,0,0,6,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce6122106)] ?_
  decide +kernel

theorem step301393 : Forces 13 101 13 [1,8,3,0,10,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step376039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376040⟩, True.intro⟩, True.intro⟩, step376041⟩, step376042⟩, True.intro⟩, step376043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209021 : Forces 13 101 12 [1,8,3,0,10,4,0,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301393
  decide +kernel

theorem step132575 : Forces 13 101 11 [1,8,3,0,10,4,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209021
  decide +kernel

theorem step376044 : Forces 13 101 14 [1,8,3,0,0,4,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step376045 : Forces 13 101 14 [1,8,3,13,0,4,10,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step376046 : Forces 13 101 14 [1,8,3,0,13,4,10,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step438053 : Forces 13 101 16 [1,8,3,0,0,4,10,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step438054 : Forces 13 101 16 [1,8,3,15,0,4,10,13,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step438055 : Forces 13 101 16 [1,8,3,0,15,4,10,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step438056 : Forces 13 101 16 [1,8,3,0,0,4,10,13,6,15,5,2] [] Required := by
  refine priced 2 [(1,p 0x6922106)] ?_
  decide +kernel

theorem step417398 : Forces 13 101 15 [1,8,3,0,0,4,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step438053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438054⟩, step438055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376047 : Forces 13 101 14 [1,8,3,0,0,4,10,13,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step417398
  decide +kernel

theorem step376048 : Forces 13 101 14 [1,8,3,0,0,4,10,0,6,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x4c841c6922106)] ?_
  decide +kernel

theorem step301394 : Forces 13 101 13 [1,8,3,0,0,4,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step376044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376045⟩, step376046⟩, True.intro⟩, True.intro⟩, step376047⟩, True.intro⟩, step376048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209022 : Forces 13 101 12 [1,8,3,0,0,4,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301394
  decide +kernel

theorem step132576 : Forces 13 101 11 [1,8,3,0,0,4,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209022
  decide +kernel

theorem step376049 : Forces 13 101 14 [1,8,3,0,0,4,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376050 : Forces 13 101 14 [1,8,3,13,0,4,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step417399 : Forces 13 101 15 [1,8,3,0,13,4,0,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417400 : Forces 13 101 15 [1,8,3,14,13,4,0,10,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438057 : Forces 13 101 16 [1,8,3,0,13,4,14,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438058 : Forces 13 101 16 [1,8,3,15,13,4,14,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 8 28 ?_
  decide +kernel

theorem step438059 : Forces 13 101 16 [1,8,3,0,13,4,14,10,6,15,5,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step417401 : Forces 13 101 15 [1,8,3,0,13,4,14,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step438057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417402 : Forces 13 101 15 [1,8,3,0,13,4,0,10,6,14,5,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step376051 : Forces 13 101 14 [1,8,3,0,13,4,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step417399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417400⟩, True.intro⟩, True.intro⟩, step417401⟩, True.intro⟩, True.intro⟩, step417402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417403 : Forces 13 101 15 [1,8,3,0,0,4,13,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417404 : Forces 13 101 15 [1,8,3,14,0,4,13,10,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438060 : Forces 13 101 16 [1,8,3,0,14,4,13,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438061 : Forces 13 101 16 [1,8,3,15,14,4,13,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step438062 : Forces 13 101 16 [1,8,3,0,14,4,13,10,6,15,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step417405 : Forces 13 101 15 [1,8,3,0,14,4,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step438060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417406 : Forces 13 101 15 [1,8,3,0,0,4,13,10,6,14,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step376052 : Forces 13 101 14 [1,8,3,0,0,4,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step417403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417404⟩, step417405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376053 : Forces 13 101 14 [1,8,3,0,0,4,0,10,6,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step301395 : Forces 13 101 13 [1,8,3,0,0,4,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step376049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376050⟩, step376051⟩, True.intro⟩, step376052⟩, True.intro⟩, True.intro⟩, step376053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209023 : Forces 13 101 12 [1,8,3,0,0,4,0,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301395
  decide +kernel

theorem step132577 : Forces 13 101 11 [1,8,3,0,0,4,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209023
  decide +kernel

theorem step132578 : Forces 13 101 11 [1,8,3,0,0,4,0,0,6,10,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x4cf1ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step73036 : Forces 13 101 10 [1,8,3,0,0,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132574⟩, step132575⟩, True.intro⟩, step132576⟩, step132577⟩, True.intro⟩, step132578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33967 : Forces 13 101 9 [1,8,3,0,0,4,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73036
  decide +kernel

theorem step33968 : Forces 13 101 9 [1,0,3,8,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(714,p 0x3262925d324e61e314818a3122082),(715,p 0x3262924d324e61e314818a3122082)] ?_
  decide +kernel

theorem step73037 : Forces 13 101 10 [1,0,3,0,8,4,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73038 : Forces 13 101 10 [1,9,3,0,8,4,0,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73039 : Forces 13 101 10 [1,0,3,9,8,4,0,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132579 : Forces 13 101 11 [1,0,3,0,8,4,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132580 : Forces 13 101 11 [1,10,3,0,8,4,9,0,6,0,5,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132581 : Forces 13 101 11 [1,0,3,10,8,4,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132582 : Forces 13 101 11 [1,0,3,0,8,4,9,10,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132583 : Forces 13 101 11 [1,0,3,0,8,4,9,0,6,10,5,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step73040 : Forces 13 101 10 [1,0,3,0,8,4,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132580⟩, True.intro⟩, step132581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132582⟩, True.intro⟩, step132583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132584 : Forces 13 101 11 [1,0,3,0,8,4,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step132585 : Forces 13 101 11 [1,10,3,0,8,4,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step132586 : Forces 13 101 11 [1,0,3,10,8,4,0,9,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step132587 : Forces 13 101 11 [1,0,3,0,8,4,10,9,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132588 : Forces 13 101 11 [1,0,3,0,8,4,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step73041 : Forces 13 101 10 [1,0,3,0,8,4,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step132584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132585⟩, True.intro⟩, step132586⟩, True.intro⟩, True.intro⟩, step132587⟩, True.intro⟩, True.intro⟩, step132588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73042 : Forces 13 101 10 [1,0,3,0,8,4,0,0,6,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33969 : Forces 13 101 9 [1,0,3,0,8,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step73037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73038⟩, True.intro⟩, step73039⟩, True.intro⟩, True.intro⟩, step73040⟩, step73041⟩, True.intro⟩, step73042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73043 : Forces 13 101 10 [1,0,3,0,0,4,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73044 : Forces 13 101 10 [1,9,3,0,0,4,8,0,6,0,5,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73045 : Forces 13 101 10 [1,0,3,9,0,4,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step132589 : Forces 13 101 11 [1,0,3,0,9,4,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132590 : Forces 13 101 11 [1,10,3,0,9,4,8,0,6,0,5,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step132591 : Forces 13 101 11 [1,0,3,10,9,4,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132592 : Forces 13 101 11 [1,0,3,0,9,4,8,10,6,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132593 : Forces 13 101 11 [1,0,3,0,9,4,8,0,6,10,5,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step73046 : Forces 13 101 10 [1,0,3,0,9,4,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132590⟩, True.intro⟩, step132591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132592⟩, True.intro⟩, step132593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73047 : Forces 13 101 10 [1,0,3,0,0,4,8,9,6,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step73048 : Forces 13 101 10 [1,0,3,0,0,4,8,0,6,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step33970 : Forces 13 101 9 [1,0,3,0,0,4,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step73043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73044⟩, True.intro⟩, step73045⟩, step73046⟩, True.intro⟩, True.intro⟩, step73047⟩, True.intro⟩, step73048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73049 : Forces 13 101 10 [1,0,3,0,0,4,0,8,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step209024 : Forces 13 101 12 [1,9,3,0,0,4,0,8,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step209025 : Forces 13 101 12 [1,9,3,11,0,4,0,8,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step446374 : Forces 13 101 17 [1,9,3,0,11,4,0,8,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446375 : Forces 13 101 17 [1,9,3,16,11,4,0,8,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step449797 : Forces 13 101 18 [1,9,3,0,11,4,16,8,6,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449798 : Forces 13 101 18 [1,9,3,17,11,4,16,8,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449799 : Forces 13 101 18 [1,9,3,0,11,4,16,8,6,17,5,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step446376 : Forces 13 101 17 [1,9,3,0,11,4,16,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step449797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449800 : Forces 13 101 18 [1,9,3,0,11,4,0,8,6,16,5,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449801 : Forces 13 101 18 [1,9,3,17,11,4,0,8,6,16,5,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step449802 : Forces 13 101 18 [1,9,3,0,11,4,17,8,6,16,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step446377 : Forces 13 101 17 [1,9,3,0,11,4,0,8,6,16,5,2] [] Required := by
  refine splitGap ?_ step449800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449801⟩, True.intro⟩, True.intro⟩, step449802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438063 : Forces 13 101 16 [1,9,3,0,11,4,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step446374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446375⟩, True.intro⟩, True.intro⟩, step446376⟩, True.intro⟩, True.intro⟩, step446377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417407 : Forces 13 101 15 [1,9,3,0,11,4,0,8,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438063
  decide +kernel

theorem step376054 : Forces 13 101 14 [1,9,3,0,11,4,0,8,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step417407
  decide +kernel

theorem step301396 : Forces 13 101 13 [1,9,3,0,11,4,0,8,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376054
  decide +kernel

theorem step209026 : Forces 13 101 12 [1,9,3,0,11,4,0,8,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301396
  decide +kernel

theorem step209027 : Forces 13 101 12 [1,9,3,0,0,4,11,8,6,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0xa5286922106)] ?_
  decide +kernel

theorem step209028 : Forces 13 101 12 [1,9,3,0,0,4,0,8,6,11,5,2] [] Required := by
  refine priced 10001 [(455,p 0x1528e62278c41862083102),(113,p 0x1324e62268c41862083102),(1364,p 0x4473986922106)] ?_
  decide +kernel

theorem step132594 : Forces 13 101 11 [1,9,3,0,0,4,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step209024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209025⟩, step209026⟩, True.intro⟩, step209027⟩, True.intro⟩, True.intro⟩, step209028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73050 : Forces 13 101 10 [1,9,3,0,0,4,0,8,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132594
  decide +kernel

theorem step73051 : Forces 13 101 10 [1,0,3,9,0,4,0,8,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step73052 : Forces 13 101 10 [1,0,3,0,9,4,0,8,6,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73053 : Forces 13 101 10 [1,0,3,0,0,4,9,8,6,0,5,2] [] Required := by
  refine priced 10003 [(1047,p 0x64c5245a9044d1883122082),(232,p 0x3252923c910830e1882),(233,p 0x529434910830e1882),(232,p 0x52942c910830e1882),(233,p 0x14a50b10840e1882)] ?_
  decide +kernel

theorem step73054 : Forces 13 101 10 [1,0,3,0,0,4,0,8,6,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33971 : Forces 13 101 9 [1,0,3,0,0,4,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step73049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73050⟩, True.intro⟩, step73051⟩, step73052⟩, True.intro⟩, step73053⟩, True.intro⟩, True.intro⟩, step73054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33972 : Forces 13 101 9 [1,0,3,0,0,4,0,0,6,8,5,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15024 : Forces 13 101 8 [1,0,3,0,0,4,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33967⟩, True.intro⟩, step33968⟩, step33969⟩, True.intro⟩, step33970⟩, step33971⟩, True.intro⟩, step33972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6944 : Forces 13 101 7 [1,0,3,0,0,4,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15024
  decide +kernel

end Pure13L101
