import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34536 : Forces 13 101 9 [1,0,3,0,0,5,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step133208 : Forces 13 101 11 [1,8,3,0,0,5,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step133209 : Forces 13 101 11 [1,8,3,10,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(392,p 0x1964c4a0a92731118a40c51862883142),(981,p 0x32a92941120e61a2948),(196,p 0xaa64a50447398314a),(1960,p 0xa92948739c294a)] ?_
  decide +kernel

theorem step376279 : Forces 13 101 14 [1,8,3,0,10,5,0,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step376280 : Forces 13 101 14 [1,8,3,13,10,5,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step376281 : Forces 13 101 14 [1,8,3,0,10,5,13,7,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x6532528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step417672 : Forces 13 101 15 [1,8,3,0,10,5,0,7,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417673 : Forces 13 101 15 [1,8,3,14,10,5,0,7,13,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step446528 : Forces 13 101 17 [1,8,3,0,10,5,14,7,13,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446529 : Forces 13 101 17 [1,8,3,16,10,5,14,7,13,0,4,2] [] Required := by
  refine collision 2 6 6 9 34 ?_
  decide +kernel

theorem step446530 : Forces 13 101 17 [1,8,3,0,10,5,14,7,13,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438312 : Forces 13 101 16 [1,8,3,0,10,5,14,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step446528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417674 : Forces 13 101 15 [1,8,3,0,10,5,14,7,13,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438312
  decide +kernel

theorem step417675 : Forces 13 101 15 [1,8,3,0,10,5,0,7,13,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376282 : Forces 13 101 14 [1,8,3,0,10,5,0,7,13,0,4,2] [] Required := by
  refine splitGap ?_ step417672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417673⟩, True.intro⟩, True.intro⟩, step417674⟩, True.intro⟩, True.intro⟩, step417675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376283 : Forces 13 101 14 [1,8,3,0,10,5,0,7,0,13,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a521ce7122106),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step301618 : Forces 13 101 13 [1,8,3,0,10,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step376279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376280⟩, True.intro⟩, True.intro⟩, step376281⟩, True.intro⟩, step376282⟩, step376283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209404 : Forces 13 101 12 [1,8,3,0,10,5,0,7,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301618
  decide +kernel

theorem step133210 : Forces 13 101 11 [1,8,3,0,10,5,0,7,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209404
  decide +kernel

theorem step133211 : Forces 13 101 11 [1,8,3,0,0,5,10,7,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step376284 : Forces 13 101 14 [1,8,3,0,0,5,0,7,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step417676 : Forces 13 101 15 [1,8,3,13,0,5,0,7,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step438313 : Forces 13 101 16 [1,8,3,13,14,5,0,7,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step438314 : Forces 13 101 16 [1,8,3,13,14,5,15,7,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step438315 : Forces 13 101 16 [1,8,3,13,14,5,0,7,10,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417677 : Forces 13 101 15 [1,8,3,13,14,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step438313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438314⟩, True.intro⟩, True.intro⟩, step438315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438316 : Forces 13 101 16 [1,8,3,13,0,5,14,7,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step438317 : Forces 13 101 16 [1,8,3,13,15,5,14,7,10,0,4,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step438318 : Forces 13 101 16 [1,8,3,13,0,5,14,7,10,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417678 : Forces 13 101 15 [1,8,3,13,0,5,14,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step438316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417679 : Forces 13 101 15 [1,8,3,13,0,5,0,7,10,14,4,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step376285 : Forces 13 101 14 [1,8,3,13,0,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step417676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417677⟩, True.intro⟩, step417678⟩, True.intro⟩, True.intro⟩, step417679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417680 : Forces 13 101 15 [1,8,3,0,13,5,0,7,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417681 : Forces 13 101 15 [1,8,3,14,13,5,0,7,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438319 : Forces 13 101 16 [1,8,3,0,13,5,14,7,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438320 : Forces 13 101 16 [1,8,3,15,13,5,14,7,10,0,4,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step438321 : Forces 13 101 16 [1,8,3,0,13,5,14,7,10,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417682 : Forces 13 101 15 [1,8,3,0,13,5,14,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step438319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417683 : Forces 13 101 15 [1,8,3,0,13,5,0,7,10,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376286 : Forces 13 101 14 [1,8,3,0,13,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step417680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417681⟩, True.intro⟩, True.intro⟩, step417682⟩, True.intro⟩, True.intro⟩, step417683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376287 : Forces 13 101 14 [1,8,3,0,0,5,13,7,10,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xc5286922106),(1,p 0xa5286922106)] ?_
  decide +kernel

theorem step376288 : Forces 13 101 14 [1,8,3,0,0,5,0,7,10,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301619 : Forces 13 101 13 [1,8,3,0,0,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step376284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376285⟩, step376286⟩, True.intro⟩, step376287⟩, True.intro⟩, True.intro⟩, step376288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209405 : Forces 13 101 12 [1,8,3,0,0,5,0,7,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301619
  decide +kernel

theorem step133212 : Forces 13 101 11 [1,8,3,0,0,5,0,7,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209405
  decide +kernel

theorem step133213 : Forces 13 101 11 [1,8,3,0,0,5,0,7,0,10,4,2] [] Required := by
  refine priced 10001 [(1176,p 0xa92941120e61a58841842082102),(589,p 0xa92941120e61a48841842082102),(588,p 0x992940f1ce61a2108),(1176,p 0x264a501ce71a2108),(589,p 0x12948739c314a),(588,p 0x94a4294a)] ?_
  decide +kernel

theorem step73715 : Forces 13 101 10 [1,8,3,0,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133209⟩, step133210⟩, True.intro⟩, step133211⟩, True.intro⟩, step133212⟩, step133213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34537 : Forces 13 101 9 [1,8,3,0,0,5,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73715
  decide +kernel

theorem step73716 : Forces 13 101 10 [1,0,3,8,0,5,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step73717 : Forces 13 101 10 [1,9,3,8,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step73718 : Forces 13 101 10 [1,0,3,8,9,5,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step133214 : Forces 13 101 11 [1,0,3,8,0,5,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133215 : Forces 13 101 11 [1,10,3,8,0,5,9,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step133216 : Forces 13 101 11 [1,0,3,8,10,5,9,7,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step133217 : Forces 13 101 11 [1,0,3,8,0,5,9,7,10,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133218 : Forces 13 101 11 [1,0,3,8,0,5,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73719 : Forces 13 101 10 [1,0,3,8,0,5,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133215⟩, True.intro⟩, True.intro⟩, step133216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133217⟩, step133218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73720 : Forces 13 101 10 [1,0,3,8,0,5,0,7,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step73721 : Forces 13 101 10 [1,0,3,8,0,5,0,7,0,9,4,2] [] Required := by
  refine priced 5001 [(682,p 0xc94941320e61e314818a3122082),(227,p 0x25292239cc14a50e1882)] ?_
  decide +kernel

theorem step34538 : Forces 13 101 9 [1,0,3,8,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73717⟩, True.intro⟩, True.intro⟩, step73718⟩, True.intro⟩, step73719⟩, True.intro⟩, step73720⟩, step73721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73722 : Forces 13 101 10 [1,0,3,0,8,5,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73723 : Forces 13 101 10 [1,9,3,0,8,5,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step73724 : Forces 13 101 10 [1,0,3,9,8,5,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step73725 : Forces 13 101 10 [1,0,3,0,8,5,9,7,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133219 : Forces 13 101 11 [1,0,3,0,8,5,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133220 : Forces 13 101 11 [1,10,3,0,8,5,0,7,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133221 : Forces 13 101 11 [1,0,3,10,8,5,0,7,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step209406 : Forces 13 101 12 [1,0,3,0,8,5,10,7,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209407 : Forces 13 101 12 [1,11,3,0,8,5,10,7,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209408 : Forces 13 101 12 [1,0,3,11,8,5,10,7,9,0,4,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step209409 : Forces 13 101 12 [1,0,3,0,8,5,10,7,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133222 : Forces 13 101 11 [1,0,3,0,8,5,10,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step209406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209407⟩, True.intro⟩, step209408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133223 : Forces 13 101 11 [1,0,3,0,8,5,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73726 : Forces 13 101 10 [1,0,3,0,8,5,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step133219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133220⟩, True.intro⟩, step133221⟩, True.intro⟩, True.intro⟩, step133222⟩, True.intro⟩, True.intro⟩, step133223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73727 : Forces 13 101 10 [1,0,3,0,8,5,0,7,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34539 : Forces 13 101 9 [1,0,3,0,8,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73723⟩, True.intro⟩, step73724⟩, True.intro⟩, True.intro⟩, step73725⟩, True.intro⟩, step73726⟩, step73727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73728 : Forces 13 101 10 [1,0,3,0,0,5,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73729 : Forces 13 101 10 [1,9,3,0,0,5,8,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step133224 : Forces 13 101 11 [1,0,3,9,0,5,8,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133225 : Forces 13 101 11 [1,10,3,9,0,5,8,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133226 : Forces 13 101 11 [1,0,3,9,10,5,8,7,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133227 : Forces 13 101 11 [1,0,3,9,0,5,8,7,10,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133228 : Forces 13 101 11 [1,0,3,9,0,5,8,7,0,10,4,2] [] Required := by
  refine priced 9998 [(517,p 0x64c4a0624e312626414820a31a3082),(1207,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step73730 : Forces 13 101 10 [1,0,3,9,0,5,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step133224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133225⟩, True.intro⟩, True.intro⟩, step133226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133227⟩, step133228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73731 : Forces 13 101 10 [1,0,3,0,9,5,8,7,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133229 : Forces 13 101 11 [1,0,3,0,0,5,8,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133230 : Forces 13 101 11 [1,10,3,0,0,5,8,7,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133231 : Forces 13 101 11 [1,0,3,10,0,5,8,7,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step133232 : Forces 13 101 11 [1,0,3,0,10,5,8,7,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133233 : Forces 13 101 11 [1,0,3,0,0,5,8,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73732 : Forces 13 101 10 [1,0,3,0,0,5,8,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step133229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133230⟩, True.intro⟩, step133231⟩, step133232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73733 : Forces 13 101 10 [1,0,3,0,0,5,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34540 : Forces 13 101 9 [1,0,3,0,0,5,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step73728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73729⟩, True.intro⟩, step73730⟩, step73731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73732⟩, step73733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73734 : Forces 13 101 10 [1,0,3,0,0,5,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step209410 : Forces 13 101 12 [1,9,3,0,0,5,0,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step209411 : Forces 13 101 12 [1,9,3,11,0,5,0,7,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc3c62903146),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step417684 : Forces 13 101 15 [1,9,3,0,11,5,0,7,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417685 : Forces 13 101 15 [1,9,3,14,11,5,0,7,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step449851 : Forces 13 101 18 [1,9,3,0,11,5,14,7,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449852 : Forces 13 101 18 [1,9,3,17,11,5,14,7,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449853 : Forces 13 101 18 [1,9,3,0,11,5,14,7,8,17,4,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step446531 : Forces 13 101 17 [1,9,3,0,11,5,14,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step449851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438322 : Forces 13 101 16 [1,9,3,0,11,5,14,7,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446531
  decide +kernel

theorem step417686 : Forces 13 101 15 [1,9,3,0,11,5,14,7,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438322
  decide +kernel

theorem step449854 : Forces 13 101 18 [1,9,3,0,11,5,0,7,8,14,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449855 : Forces 13 101 18 [1,9,3,17,11,5,0,7,8,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step449856 : Forces 13 101 18 [1,9,3,0,11,5,17,7,8,14,4,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step446532 : Forces 13 101 17 [1,9,3,0,11,5,0,7,8,14,4,2] [] Required := by
  refine splitGap ?_ step449854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449855⟩, True.intro⟩, True.intro⟩, step449856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438323 : Forces 13 101 16 [1,9,3,0,11,5,0,7,8,14,4,2] [] Required := by
  refine advance 4 6 ?_ step446532
  decide +kernel

theorem step417687 : Forces 13 101 15 [1,9,3,0,11,5,0,7,8,14,4,2] [] Required := by
  refine advance 7 9 ?_ step438323
  decide +kernel

theorem step376289 : Forces 13 101 14 [1,9,3,0,11,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step417684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417685⟩, True.intro⟩, True.intro⟩, step417686⟩, True.intro⟩, True.intro⟩, step417687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301620 : Forces 13 101 13 [1,9,3,0,11,5,0,7,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376289
  decide +kernel

theorem step209412 : Forces 13 101 12 [1,9,3,0,11,5,0,7,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301620
  decide +kernel

theorem step209413 : Forces 13 101 12 [1,9,3,0,0,5,11,7,8,0,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0xa5286922106)] ?_
  decide +kernel

theorem step209414 : Forces 13 101 12 [1,9,3,0,0,5,0,7,8,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step133234 : Forces 13 101 11 [1,9,3,0,0,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step209410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209411⟩, step209412⟩, True.intro⟩, step209413⟩, True.intro⟩, True.intro⟩, step209414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73735 : Forces 13 101 10 [1,9,3,0,0,5,0,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133234
  decide +kernel

theorem step73736 : Forces 13 101 10 [1,0,3,9,0,5,0,7,8,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step133235 : Forces 13 101 11 [1,0,3,0,9,5,0,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133236 : Forces 13 101 11 [1,10,3,0,9,5,0,7,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133237 : Forces 13 101 11 [1,0,3,10,9,5,0,7,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133238 : Forces 13 101 11 [1,0,3,0,9,5,10,7,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133239 : Forces 13 101 11 [1,0,3,0,9,5,0,7,8,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73737 : Forces 13 101 10 [1,0,3,0,9,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step133235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133236⟩, True.intro⟩, step133237⟩, True.intro⟩, True.intro⟩, step133238⟩, True.intro⟩, True.intro⟩, step133239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133240 : Forces 13 101 11 [1,0,3,0,0,5,9,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133241 : Forces 13 101 11 [1,10,3,0,0,5,9,7,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133242 : Forces 13 101 11 [1,0,3,10,0,5,9,7,8,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133243 : Forces 13 101 11 [1,0,3,0,10,5,9,7,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133244 : Forces 13 101 11 [1,0,3,0,0,5,9,7,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73738 : Forces 13 101 10 [1,0,3,0,0,5,9,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step133240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133241⟩, True.intro⟩, step133242⟩, step133243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73739 : Forces 13 101 10 [1,0,3,0,0,5,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34541 : Forces 13 101 9 [1,0,3,0,0,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step73734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73735⟩, True.intro⟩, step73736⟩, step73737⟩, True.intro⟩, step73738⟩, True.intro⟩, True.intro⟩, step73739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73740 : Forces 13 101 10 [1,0,3,0,0,5,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73741 : Forces 13 101 10 [1,9,3,0,0,5,0,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73742 : Forces 13 101 10 [1,0,3,9,0,5,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step73743 : Forces 13 101 10 [1,0,3,0,9,5,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step73744 : Forces 13 101 10 [1,0,3,0,0,5,9,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step73745 : Forces 13 101 10 [1,0,3,0,0,5,0,7,9,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x2e51cc4d120831a3082),(104,p 0x2e51cc4cf1c831a3082),(48,p 0x2e51cc44f1c831a3082),(19,p 0x2e41cc44f1c83162882),(200,p 0x2e41cc44d1883162882),(219,p 0x2a41cc44d1883162882),(19,p 0x2241cc3cd1483162882),(95,p 0x2241cc3cb1483122082),(19,p 0x2241cc34b1483122082),(915,p 0x2239cc34910830e1882)] ?_
  decide +kernel

theorem step34542 : Forces 13 101 9 [1,0,3,0,0,5,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step73740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73741⟩, True.intro⟩, step73742⟩, step73743⟩, True.intro⟩, step73744⟩, True.intro⟩, step73745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15433 : Forces 13 101 8 [1,0,3,0,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step34536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34537⟩, True.intro⟩, step34538⟩, step34539⟩, True.intro⟩, step34540⟩, True.intro⟩, step34541⟩, step34542⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
