import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29789 : Forces 13 101 9 [1,0,5,0,3,0,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step117145 : Forces 13 101 11 [1,8,5,0,3,0,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step117146 : Forces 13 101 11 [1,8,5,10,3,0,0,7,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step117147 : Forces 13 101 11 [1,8,5,0,3,10,0,7,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step186848 : Forces 13 101 12 [1,8,5,0,3,0,10,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186849 : Forces 13 101 12 [1,8,5,11,3,0,10,7,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186850 : Forces 13 101 12 [1,8,5,0,3,11,10,7,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275172 : Forces 13 101 13 [1,8,5,0,3,0,10,7,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275173 : Forces 13 101 13 [1,8,5,12,3,0,10,7,11,0,2,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step445409 : Forces 13 101 17 [1,8,5,0,3,12,10,7,11,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445410 : Forces 13 101 17 [1,8,5,16,3,12,10,7,11,0,2,4] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step445411 : Forces 13 101 17 [1,8,5,0,3,12,10,7,11,16,2,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step434796 : Forces 13 101 16 [1,8,5,0,3,12,10,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step445409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409946 : Forces 13 101 15 [1,8,5,0,3,12,10,7,11,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434796
  decide +kernel

theorem step361052 : Forces 13 101 14 [1,8,5,0,3,12,10,7,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409946
  decide +kernel

theorem step275174 : Forces 13 101 13 [1,8,5,0,3,12,10,7,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361052
  decide +kernel

theorem step275175 : Forces 13 101 13 [1,8,5,0,3,0,10,7,11,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step186851 : Forces 13 101 12 [1,8,5,0,3,0,10,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step275172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275173⟩, True.intro⟩, step275174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186852 : Forces 13 101 12 [1,8,5,0,3,0,10,7,0,11,2,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step117148 : Forces 13 101 11 [1,8,5,0,3,0,10,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186849⟩, True.intro⟩, step186850⟩, True.intro⟩, True.intro⟩, step186851⟩, step186852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186853 : Forces 13 101 12 [1,8,5,0,3,0,0,7,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186854 : Forces 13 101 12 [1,8,5,11,3,0,0,7,10,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186855 : Forces 13 101 12 [1,8,5,0,3,11,0,7,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275176 : Forces 13 101 13 [1,8,5,0,3,0,11,7,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275177 : Forces 13 101 13 [1,8,5,12,3,0,11,7,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step445412 : Forces 13 101 17 [1,8,5,0,3,12,11,7,10,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445413 : Forces 13 101 17 [1,8,5,16,3,12,11,7,10,0,2,4] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step445414 : Forces 13 101 17 [1,8,5,0,3,12,11,7,10,16,2,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step434797 : Forces 13 101 16 [1,8,5,0,3,12,11,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step445412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409947 : Forces 13 101 15 [1,8,5,0,3,12,11,7,10,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434797
  decide +kernel

theorem step361053 : Forces 13 101 14 [1,8,5,0,3,12,11,7,10,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409947
  decide +kernel

theorem step275178 : Forces 13 101 13 [1,8,5,0,3,12,11,7,10,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361053
  decide +kernel

theorem step275179 : Forces 13 101 13 [1,8,5,0,3,0,11,7,10,12,2,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step186856 : Forces 13 101 12 [1,8,5,0,3,0,11,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step275176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275177⟩, True.intro⟩, step275178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186857 : Forces 13 101 12 [1,8,5,0,3,0,0,7,10,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step117149 : Forces 13 101 11 [1,8,5,0,3,0,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step186853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186854⟩, True.intro⟩, step186855⟩, step186856⟩, True.intro⟩, True.intro⟩, step186857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117150 : Forces 13 101 11 [1,8,5,0,3,0,0,7,0,10,2,4] [] Required := by
  refine priced 9998 [(833,p 0xc98941344831468c41852082902),(834,p 0x99294113c63142908),(416,p 0x4c94a079a318a)] ?_
  decide +kernel

theorem step63394 : Forces 13 101 10 [1,8,5,0,3,0,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117146⟩, True.intro⟩, step117147⟩, step117148⟩, True.intro⟩, step117149⟩, step117150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29790 : Forces 13 101 9 [1,8,5,0,3,0,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63394
  decide +kernel

theorem step29791 : Forces 13 101 9 [1,0,5,8,3,0,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step63395 : Forces 13 101 10 [1,0,5,0,3,8,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275180 : Forces 13 101 13 [1,9,5,0,3,8,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275181 : Forces 13 101 13 [1,9,5,12,3,8,0,7,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step361054 : Forces 13 101 14 [1,9,5,0,3,8,12,7,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361055 : Forces 13 101 14 [1,9,5,13,3,8,12,7,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step361056 : Forces 13 101 14 [1,9,5,0,3,8,12,7,13,0,2,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step361057 : Forces 13 101 14 [1,9,5,0,3,8,12,7,0,13,2,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step275182 : Forces 13 101 13 [1,9,5,0,3,8,12,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step361054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361056⟩, step361057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361058 : Forces 13 101 14 [1,9,5,0,3,8,0,7,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361059 : Forces 13 101 14 [1,9,5,13,3,8,0,7,12,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445415 : Forces 13 101 17 [1,9,5,0,3,8,13,7,12,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445416 : Forces 13 101 17 [1,9,5,16,3,8,13,7,12,0,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step445417 : Forces 13 101 17 [1,9,5,0,3,8,13,7,12,16,2,4] [] Required := by
  refine collision 5 8 8 10 28 ?_
  decide +kernel

theorem step434798 : Forces 13 101 16 [1,9,5,0,3,8,13,7,12,0,2,4] [] Required := by
  refine splitGap ?_ step445415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409948 : Forces 13 101 15 [1,9,5,0,3,8,13,7,12,0,2,4] [] Required := by
  refine advance 0 3 ?_ step434798
  decide +kernel

theorem step361060 : Forces 13 101 14 [1,9,5,0,3,8,13,7,12,0,2,4] [] Required := by
  refine advance 1 3 ?_ step409948
  decide +kernel

theorem step361061 : Forces 13 101 14 [1,9,5,0,3,8,0,7,12,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275183 : Forces 13 101 13 [1,9,5,0,3,8,0,7,12,0,2,4] [] Required := by
  refine splitGap ?_ step361058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361059⟩, True.intro⟩, True.intro⟩, step361060⟩, True.intro⟩, True.intro⟩, step361061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275184 : Forces 13 101 13 [1,9,5,0,3,8,0,7,0,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186858 : Forces 13 101 12 [1,9,5,0,3,8,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275181⟩, True.intro⟩, True.intro⟩, step275182⟩, True.intro⟩, step275183⟩, step275184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117151 : Forces 13 101 11 [1,9,5,0,3,8,0,7,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step186858
  decide +kernel

theorem step63396 : Forces 13 101 10 [1,9,5,0,3,8,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117151
  decide +kernel

theorem step63397 : Forces 13 101 10 [1,0,5,9,3,8,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63398 : Forces 13 101 10 [1,0,5,0,3,8,9,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63399 : Forces 13 101 10 [1,0,5,0,3,8,0,7,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63400 : Forces 13 101 10 [1,0,5,0,3,8,0,7,0,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29792 : Forces 13 101 9 [1,0,5,0,3,8,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63396⟩, True.intro⟩, step63397⟩, True.intro⟩, True.intro⟩, step63398⟩, True.intro⟩, step63399⟩, step63400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63401 : Forces 13 101 10 [1,0,5,0,3,0,8,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63402 : Forces 13 101 10 [1,9,5,0,3,0,8,7,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step63403 : Forces 13 101 10 [1,0,5,9,3,0,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63404 : Forces 13 101 10 [1,0,5,0,3,9,8,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63405 : Forces 13 101 10 [1,0,5,0,3,0,8,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63406 : Forces 13 101 10 [1,0,5,0,3,0,8,7,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29793 : Forces 13 101 9 [1,0,5,0,3,0,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63402⟩, True.intro⟩, step63403⟩, True.intro⟩, step63404⟩, True.intro⟩, True.intro⟩, step63405⟩, step63406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29794 : Forces 13 101 9 [1,0,5,0,3,0,0,7,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step63407 : Forces 13 101 10 [1,0,5,0,3,0,0,7,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step63408 : Forces 13 101 10 [1,9,5,0,3,0,0,7,0,8,2,4] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step63409 : Forces 13 101 10 [1,0,5,9,3,0,0,7,0,8,2,4] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step63410 : Forces 13 101 10 [1,0,5,0,3,9,0,7,0,8,2,4] [] Required := by
  refine priced 9999 [(283,p 0xc98941320e610728d1883162882),(283,p 0xc98941320e610728d1883122082),(1132,p 0xb92941120e60e728b14830e1882),(377,p 0x94a439ce10840e1882)] ?_
  decide +kernel

theorem step186859 : Forces 13 101 12 [1,0,5,0,3,0,9,7,0,8,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step186860 : Forces 13 101 12 [1,11,5,0,3,0,9,7,0,8,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step186861 : Forces 13 101 12 [1,0,5,11,3,0,9,7,0,8,2,4] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step186862 : Forces 13 101 12 [1,0,5,0,3,11,9,7,0,8,2,4] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step186863 : Forces 13 101 12 [1,0,5,0,3,0,9,7,11,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step117152 : Forces 13 101 11 [1,0,5,0,3,0,9,7,0,8,2,4] [] Required := by
  refine splitGap ?_ step186859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step186860⟩, True.intro⟩, step186861⟩, True.intro⟩, step186862⟩, True.intro⟩, True.intro⟩, step186863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63411 : Forces 13 101 10 [1,0,5,0,3,0,9,7,0,8,2,4] [] Required := by
  refine advance 9 11 ?_ step117152
  decide +kernel

theorem step63412 : Forces 13 101 10 [1,0,5,0,3,0,0,7,9,8,2,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step29795 : Forces 13 101 9 [1,0,5,0,3,0,0,7,0,8,2,4] [] Required := by
  refine splitGap ?_ step63407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63408⟩, True.intro⟩, step63409⟩, True.intro⟩, step63410⟩, step63411⟩, True.intro⟩, step63412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13702 : Forces 13 101 8 [1,0,5,0,3,0,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29790⟩, True.intro⟩, step29791⟩, True.intro⟩, step29792⟩, step29793⟩, True.intro⟩, step29794⟩, step29795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29796 : Forces 13 101 9 [1,0,5,0,3,0,0,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step117153 : Forces 13 101 11 [1,8,5,0,3,0,0,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step117154 : Forces 13 101 11 [1,8,5,10,3,0,0,0,7,0,2,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step117155 : Forces 13 101 11 [1,8,5,0,3,10,0,0,7,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step186864 : Forces 13 101 12 [1,8,5,0,3,0,10,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186865 : Forces 13 101 12 [1,8,5,11,3,0,10,0,7,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186866 : Forces 13 101 12 [1,8,5,0,3,11,10,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275185 : Forces 13 101 13 [1,8,5,0,3,0,10,11,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275186 : Forces 13 101 13 [1,8,5,12,3,0,10,11,7,0,2,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step445418 : Forces 13 101 17 [1,8,5,0,3,12,10,11,7,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445419 : Forces 13 101 17 [1,8,5,16,3,12,10,11,7,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step445420 : Forces 13 101 17 [1,8,5,0,3,12,10,11,7,16,2,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step434799 : Forces 13 101 16 [1,8,5,0,3,12,10,11,7,0,2,4] [] Required := by
  refine splitGap ?_ step445418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409949 : Forces 13 101 15 [1,8,5,0,3,12,10,11,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434799
  decide +kernel

theorem step361062 : Forces 13 101 14 [1,8,5,0,3,12,10,11,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409949
  decide +kernel

theorem step275187 : Forces 13 101 13 [1,8,5,0,3,12,10,11,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361062
  decide +kernel

theorem step275188 : Forces 13 101 13 [1,8,5,0,3,0,10,11,7,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step186867 : Forces 13 101 12 [1,8,5,0,3,0,10,11,7,0,2,4] [] Required := by
  refine splitGap ?_ step275185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275186⟩, True.intro⟩, step275187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186868 : Forces 13 101 12 [1,8,5,0,3,0,10,0,7,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117156 : Forces 13 101 11 [1,8,5,0,3,0,10,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186865⟩, True.intro⟩, step186866⟩, True.intro⟩, step186867⟩, True.intro⟩, step186868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186869 : Forces 13 101 12 [1,8,5,0,3,0,0,10,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step186870 : Forces 13 101 12 [1,8,5,11,3,0,0,10,7,0,2,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step186871 : Forces 13 101 12 [1,8,5,0,3,11,0,10,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step275189 : Forces 13 101 13 [1,8,5,0,3,0,11,10,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275190 : Forces 13 101 13 [1,8,5,12,3,0,11,10,7,0,2,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step445421 : Forces 13 101 17 [1,8,5,0,3,12,11,10,7,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445422 : Forces 13 101 17 [1,8,5,16,3,12,11,10,7,0,2,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step445423 : Forces 13 101 17 [1,8,5,0,3,12,11,10,7,16,2,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step434800 : Forces 13 101 16 [1,8,5,0,3,12,11,10,7,0,2,4] [] Required := by
  refine splitGap ?_ step445421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409950 : Forces 13 101 15 [1,8,5,0,3,12,11,10,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434800
  decide +kernel

theorem step361063 : Forces 13 101 14 [1,8,5,0,3,12,11,10,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409950
  decide +kernel

theorem step275191 : Forces 13 101 13 [1,8,5,0,3,12,11,10,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361063
  decide +kernel

theorem step275192 : Forces 13 101 13 [1,8,5,0,3,0,11,10,7,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186872 : Forces 13 101 12 [1,8,5,0,3,0,11,10,7,0,2,4] [] Required := by
  refine splitGap ?_ step275189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275190⟩, True.intro⟩, step275191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186873 : Forces 13 101 12 [1,8,5,0,3,0,0,10,7,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step117157 : Forces 13 101 11 [1,8,5,0,3,0,0,10,7,0,2,4] [] Required := by
  refine splitGap ?_ step186869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186870⟩, True.intro⟩, step186871⟩, step186872⟩, True.intro⟩, True.intro⟩, step186873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117158 : Forces 13 101 11 [1,8,5,0,3,0,0,0,7,10,2,4] [] Required := by
  refine priced 10004 [(455,p 0x5d13c631468c41852082902),(2272,p 0x4d13c63142908),(455,p 0x4cf3463142908)] ?_
  decide +kernel

theorem step63413 : Forces 13 101 10 [1,8,5,0,3,0,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117154⟩, True.intro⟩, step117155⟩, step117156⟩, step117157⟩, True.intro⟩, step117158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29797 : Forces 13 101 9 [1,8,5,0,3,0,0,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63413
  decide +kernel

theorem step29798 : Forces 13 101 9 [1,0,5,8,3,0,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step63414 : Forces 13 101 10 [1,0,5,0,3,8,0,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step275193 : Forces 13 101 13 [1,9,5,0,3,8,0,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step275194 : Forces 13 101 13 [1,9,5,12,3,8,0,0,7,0,2,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step361064 : Forces 13 101 14 [1,9,5,0,3,8,12,0,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361065 : Forces 13 101 14 [1,9,5,13,3,8,12,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361066 : Forces 13 101 14 [1,9,5,0,3,8,12,13,7,0,2,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step361067 : Forces 13 101 14 [1,9,5,0,3,8,12,0,7,13,2,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step275195 : Forces 13 101 13 [1,9,5,0,3,8,12,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step361064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361066⟩, True.intro⟩, step361067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361068 : Forces 13 101 14 [1,9,5,0,3,8,0,12,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361069 : Forces 13 101 14 [1,9,5,13,3,8,0,12,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445424 : Forces 13 101 17 [1,9,5,0,3,8,13,12,7,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445425 : Forces 13 101 17 [1,9,5,16,3,8,13,12,7,0,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step445426 : Forces 13 101 17 [1,9,5,0,3,8,13,12,7,16,2,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step434801 : Forces 13 101 16 [1,9,5,0,3,8,13,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step445424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409951 : Forces 13 101 15 [1,9,5,0,3,8,13,12,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step434801
  decide +kernel

theorem step361070 : Forces 13 101 14 [1,9,5,0,3,8,13,12,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step409951
  decide +kernel

theorem step361071 : Forces 13 101 14 [1,9,5,0,3,8,0,12,7,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275196 : Forces 13 101 13 [1,9,5,0,3,8,0,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step361068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361069⟩, True.intro⟩, True.intro⟩, step361070⟩, True.intro⟩, True.intro⟩, step361071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275197 : Forces 13 101 13 [1,9,5,0,3,8,0,0,7,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step186874 : Forces 13 101 12 [1,9,5,0,3,8,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275194⟩, True.intro⟩, True.intro⟩, step275195⟩, step275196⟩, True.intro⟩, step275197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117159 : Forces 13 101 11 [1,9,5,0,3,8,0,0,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step186874
  decide +kernel

theorem step63415 : Forces 13 101 10 [1,9,5,0,3,8,0,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117159
  decide +kernel

theorem step63416 : Forces 13 101 10 [1,0,5,9,3,8,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step117160 : Forces 13 101 11 [1,0,5,0,3,8,9,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step117161 : Forces 13 101 11 [1,10,5,0,3,8,9,0,7,0,2,4] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step117162 : Forces 13 101 11 [1,0,5,10,3,8,9,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117163 : Forces 13 101 11 [1,0,5,0,3,8,9,10,7,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step117164 : Forces 13 101 11 [1,0,5,0,3,8,9,0,7,10,2,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63417 : Forces 13 101 10 [1,0,5,0,3,8,9,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117161⟩, True.intro⟩, step117162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117163⟩, True.intro⟩, step117164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63418 : Forces 13 101 10 [1,0,5,0,3,8,0,9,7,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63419 : Forces 13 101 10 [1,0,5,0,3,8,0,0,7,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29799 : Forces 13 101 9 [1,0,5,0,3,8,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63415⟩, True.intro⟩, step63416⟩, True.intro⟩, True.intro⟩, step63417⟩, step63418⟩, True.intro⟩, step63419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63420 : Forces 13 101 10 [1,0,5,0,3,0,8,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186875 : Forces 13 101 12 [1,9,5,0,3,0,8,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186876 : Forces 13 101 12 [1,9,5,11,3,0,8,0,7,0,2,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step186877 : Forces 13 101 12 [1,9,5,0,3,11,8,0,7,0,2,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step275198 : Forces 13 101 13 [1,9,5,0,3,0,8,11,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275199 : Forces 13 101 13 [1,9,5,12,3,0,8,11,7,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step275200 : Forces 13 101 13 [1,9,5,0,3,12,8,11,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step275201 : Forces 13 101 13 [1,9,5,0,3,0,8,11,7,12,2,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step186878 : Forces 13 101 12 [1,9,5,0,3,0,8,11,7,0,2,4] [] Required := by
  refine splitGap ?_ step275198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275199⟩, True.intro⟩, step275200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186879 : Forces 13 101 12 [1,9,5,0,3,0,8,0,7,11,2,4] [] Required := by
  refine priced 9999 [(588,p 0x264a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step117165 : Forces 13 101 11 [1,9,5,0,3,0,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186876⟩, True.intro⟩, step186877⟩, True.intro⟩, step186878⟩, True.intro⟩, step186879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63421 : Forces 13 101 10 [1,9,5,0,3,0,8,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117165
  decide +kernel

theorem step63422 : Forces 13 101 10 [1,0,5,9,3,0,8,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step117166 : Forces 13 101 11 [1,0,5,0,3,9,8,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step361072 : Forces 13 101 14 [1,10,5,0,3,9,8,0,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361073 : Forces 13 101 14 [1,10,5,13,3,9,8,0,7,0,2,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step361074 : Forces 13 101 14 [1,10,5,0,3,9,8,13,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step361075 : Forces 13 101 14 [1,10,5,0,3,9,8,0,7,13,2,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step275202 : Forces 13 101 13 [1,10,5,0,3,9,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step361072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361074⟩, True.intro⟩, step361075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186880 : Forces 13 101 12 [1,10,5,0,3,9,8,0,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275202
  decide +kernel

theorem step117167 : Forces 13 101 11 [1,10,5,0,3,9,8,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186880
  decide +kernel

theorem step117168 : Forces 13 101 11 [1,0,5,10,3,9,8,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117169 : Forces 13 101 11 [1,0,5,0,3,9,8,10,7,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step117170 : Forces 13 101 11 [1,0,5,0,3,9,8,0,7,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63423 : Forces 13 101 10 [1,0,5,0,3,9,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117167⟩, True.intro⟩, step117168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117169⟩, True.intro⟩, step117170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63424 : Forces 13 101 10 [1,0,5,0,3,0,8,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63425 : Forces 13 101 10 [1,0,5,0,3,0,8,0,7,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29800 : Forces 13 101 9 [1,0,5,0,3,0,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63421⟩, True.intro⟩, step63422⟩, True.intro⟩, step63423⟩, True.intro⟩, step63424⟩, True.intro⟩, step63425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29801 : Forces 13 101 9 [1,0,5,0,3,0,0,8,7,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29802 : Forces 13 101 9 [1,0,5,0,3,0,0,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13703 : Forces 13 101 8 [1,0,5,0,3,0,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29797⟩, True.intro⟩, step29798⟩, True.intro⟩, step29799⟩, step29800⟩, step29801⟩, True.intro⟩, step29802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13704 : Forces 13 101 8 [1,0,5,0,3,0,0,0,0,7,2,4] [] Required := by
  refine priced 10001 [(588,p 0x32ca6890628d1883162882),(883,p 0x329a278e628b14830e1882),(147,p 0x2a8a278e628b14830e1882),(588,p 0x113cd18c50a1082),(1176,p 0x2239ce)] ?_
  decide +kernel

theorem step2608 : Forces 13 101 6 [1,0,0,5,3,0,0,0,0,0,2,4] [] Required := by
  refine priced 10005 [(132,p 0xcb2cae992628931079a3082),(131,p 0xcb2ca699062883105962882),(198,p 0xcb2ba689062883105962882),(131,p 0xcb2ba689062873105962882),(461,p 0xcb2ba688e62873105962882),(526,p 0x5d344f18c60a1082)] ?_
  decide +kernel

end Pure13L101
