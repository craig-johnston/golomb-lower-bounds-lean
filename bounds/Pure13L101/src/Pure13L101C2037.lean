import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20617 : Forces 13 101 8 [4,1,0,0,3,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20618 : Forces 13 101 8 [4,1,7,0,3,0,0,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262925534c831468a41852082902),(1,p 0x32a94a4913c63182108),(1,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step20619 : Forces 13 101 8 [4,1,0,7,3,0,0,0,6,0,0,2] [] Required := by
  refine priced 9997 [(357,p 0xcb262926554c8314398834618828c2),(357,p 0xcb262926554c831439882c518828c2),(357,p 0xcb2629255344731439882c518820c2),(358,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step20620 : Forces 13 101 8 [4,1,0,0,3,7,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step47341 : Forces 13 101 9 [4,1,0,0,3,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47342 : Forces 13 101 9 [4,1,8,0,3,0,7,0,6,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step47343 : Forces 13 101 9 [4,1,0,8,3,0,7,0,6,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step47344 : Forces 13 101 9 [4,1,0,0,3,8,7,0,6,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x19314a10840b1c318818c2)] ?_
  decide +kernel

theorem step47345 : Forces 13 101 9 [4,1,0,0,3,0,7,8,6,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47346 : Forces 13 101 9 [4,1,0,0,3,0,7,0,6,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97214 : Forces 13 101 10 [4,1,0,0,3,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97215 : Forces 13 101 10 [4,1,9,0,3,0,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97216 : Forces 13 101 10 [4,1,0,9,3,0,7,0,6,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0x19314932520e4c831439882c518828c2),(588,p 0x1931492a4a0e44731439882c518820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step97217 : Forces 13 101 10 [4,1,0,0,3,9,7,0,6,0,8,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e250612828f34618828c2),(357,p 0x64a524990838b1c318818c2),(358,p 0x19294910840b1c318818c2)] ?_
  decide +kernel

theorem step97218 : Forces 13 101 10 [4,1,0,0,3,0,7,9,6,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step97219 : Forces 13 101 10 [4,1,0,0,3,0,7,0,6,9,8,2] [] Required := by
  refine priced 10000 [(465,p 0x64a41c990628f2c518828c2),(233,p 0x54941c88e628f2c518820c2),(232,p 0x54941c88e628d2c518820c2),(698,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47347 : Forces 13 101 9 [4,1,0,0,3,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step97214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97215⟩, step97216⟩, True.intro⟩, step97217⟩, True.intro⟩, step97218⟩, True.intro⟩, step97219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20621 : Forces 13 101 8 [4,1,0,0,3,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step47341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47342⟩, step47343⟩, True.intro⟩, step47344⟩, True.intro⟩, step47345⟩, True.intro⟩, step47346⟩, step47347⟩, True.intro⟩
  decide +kernel

theorem step20622 : Forces 13 101 8 [4,1,0,0,3,0,0,7,6,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20623 : Forces 13 101 8 [4,1,0,0,3,0,0,0,6,7,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step47348 : Forces 13 101 9 [4,1,0,0,3,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47349 : Forces 13 101 9 [4,1,8,0,3,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47350 : Forces 13 101 9 [4,1,0,8,3,0,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x3262926534c831439882c518828c2),(741,p 0x3262925d344831439882c518828c2),(370,p 0xb52889e318c)] ?_
  decide +kernel

theorem step47351 : Forces 13 101 9 [4,1,0,0,3,8,0,0,6,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x32629265524e612728f34618828c2),(715,p 0x3252924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step162993 : Forces 13 101 11 [4,1,0,0,3,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346619 : Forces 13 101 13 [4,1,10,0,3,0,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346620 : Forces 13 101 13 [4,1,10,12,3,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346621 : Forces 13 101 13 [4,1,10,0,3,12,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402709 : Forces 13 101 14 [4,1,10,0,3,0,8,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402710 : Forces 13 101 14 [4,1,10,13,3,0,8,12,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step431522 : Forces 13 101 15 [4,1,10,0,3,13,8,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431523 : Forces 13 101 15 [4,1,10,14,3,13,8,12,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step431524 : Forces 13 101 15 [4,1,10,0,3,13,8,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step402711 : Forces 13 101 14 [4,1,10,0,3,13,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step431522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402712 : Forces 13 101 14 [4,1,10,0,3,0,8,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step346622 : Forces 13 101 13 [4,1,10,0,3,0,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step402709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402710⟩, True.intro⟩, step402711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402713 : Forces 13 101 14 [4,1,10,0,3,0,8,0,6,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step402714 : Forces 13 101 14 [4,1,10,13,3,0,8,0,6,12,7,2] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step402715 : Forces 13 101 14 [4,1,10,0,3,13,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402716 : Forces 13 101 14 [4,1,10,0,3,0,8,13,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346623 : Forces 13 101 13 [4,1,10,0,3,0,8,0,6,12,7,2] [] Required := by
  refine splitGap ?_ step402713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402714⟩, True.intro⟩, step402715⟩, True.intro⟩, step402716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249553 : Forces 13 101 12 [4,1,10,0,3,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step346619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346620⟩, True.intro⟩, step346621⟩, True.intro⟩, step346622⟩, True.intro⟩, step346623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162994 : Forces 13 101 11 [4,1,10,0,3,0,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step249553
  decide +kernel

theorem step162995 : Forces 13 101 11 [4,1,0,10,3,0,8,0,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1931492e520e4c831439882c518828c2),(370,p 0x1931492a4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step249554 : Forces 13 101 12 [4,1,0,0,3,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431525 : Forces 13 101 15 [4,1,11,0,3,10,8,0,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431526 : Forces 13 101 15 [4,1,11,14,3,10,8,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444237 : Forces 13 101 16 [4,1,11,0,3,10,8,14,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444238 : Forces 13 101 16 [4,1,11,15,3,10,8,14,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step444239 : Forces 13 101 16 [4,1,11,0,3,10,8,14,6,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step431527 : Forces 13 101 15 [4,1,11,0,3,10,8,14,6,0,7,2] [] Required := by
  refine splitGap ?_ step444237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431528 : Forces 13 101 15 [4,1,11,0,3,10,8,0,6,14,7,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step402717 : Forces 13 101 14 [4,1,11,0,3,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step431525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431527⟩, True.intro⟩, step431528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346624 : Forces 13 101 13 [4,1,11,0,3,10,8,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step402717
  decide +kernel

theorem step249555 : Forces 13 101 12 [4,1,11,0,3,10,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step346624
  decide +kernel

theorem step249556 : Forces 13 101 12 [4,1,0,11,3,10,8,0,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c524c9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step249557 : Forces 13 101 12 [4,1,0,0,3,10,8,11,6,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0x64c5246290294714a30f34618828c2),(435,p 0x326292314814a38f2c518828c2),(434,p 0xa94a4891c318818c2)] ?_
  decide +kernel

theorem step249558 : Forces 13 101 12 [4,1,0,0,3,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step162996 : Forces 13 101 11 [4,1,0,0,3,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step249554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249555⟩, step249556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249557⟩, True.intro⟩, step249558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162997 : Forces 13 101 11 [4,1,0,0,3,0,8,10,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step162998 : Forces 13 101 11 [4,1,0,0,3,0,8,0,6,10,7,2] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97220 : Forces 13 101 10 [4,1,0,0,3,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step162993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162994⟩, step162995⟩, True.intro⟩, step162996⟩, True.intro⟩, step162997⟩, True.intro⟩, step162998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47352 : Forces 13 101 9 [4,1,0,0,3,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97220
  decide +kernel

theorem step47353 : Forces 13 101 9 [4,1,0,0,3,0,0,8,6,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step47354 : Forces 13 101 9 [4,1,0,0,3,0,0,0,6,8,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20624 : Forces 13 101 8 [4,1,0,0,3,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step47348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47349⟩, step47350⟩, True.intro⟩, step47351⟩, step47352⟩, step47353⟩, True.intro⟩, step47354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9235 : Forces 13 101 7 [4,1,0,0,3,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step20617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20618⟩, step20619⟩, True.intro⟩, step20620⟩, step20621⟩, step20622⟩, True.intro⟩, step20623⟩, step20624⟩, True.intro⟩
  decide +kernel

theorem step20625 : Forces 13 101 8 [4,1,0,0,3,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20626 : Forces 13 101 8 [4,1,7,0,3,0,0,0,0,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0xc98b51955544831468a41852082902),(526,p 0xc98b51544f3463142108),(526,p 0xc5ac9a279a318a),(527,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step20627 : Forces 13 101 8 [4,1,0,7,3,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step20628 : Forces 13 101 8 [4,1,0,0,3,7,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b51965524e610728f34618830c2),(263,p 0xc98b51965524e610728f34618828c2),(88,p 0xc98b5195511ce60e728d1c318818c2),(702,p 0xc98b5154d11ce60e728d1c318818c2),(526,p 0x64c5a8aa688e730b1c318818c2),(176,p 0xc5ac4210)] ?_
  decide +kernel

theorem step20629 : Forces 13 101 8 [4,1,0,0,3,0,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47355 : Forces 13 101 9 [4,1,0,0,3,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47356 : Forces 13 101 9 [4,1,8,0,3,0,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(222,p 0x64c5a8c9894154c831468a41852082902),(445,p 0x64c5a8c98941544831468a41852082902),(444,p 0x64c5a8c94941344831468a41852082902),(333,p 0xc5ac89a318a),(667,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step47357 : Forces 13 101 9 [4,1,0,8,3,0,0,7,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47358 : Forces 13 101 9 [4,1,0,0,3,8,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c98941524e610728f34618828c2),(715,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step47359 : Forces 13 101 9 [4,1,0,0,3,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step47360 : Forces 13 101 9 [4,1,0,0,3,0,0,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97221 : Forces 13 101 10 [4,1,0,0,3,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97222 : Forces 13 101 10 [4,1,9,0,3,0,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97223 : Forces 13 101 10 [4,1,0,9,3,0,0,7,0,6,8,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step249559 : Forces 13 101 12 [4,1,0,0,3,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step249560 : Forces 13 101 12 [4,1,11,0,3,9,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step249561 : Forces 13 101 12 [4,1,0,11,3,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step249562 : Forces 13 101 12 [4,1,0,0,3,9,11,7,0,6,8,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step249563 : Forces 13 101 12 [4,1,0,0,3,9,0,7,11,6,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step162999 : Forces 13 101 11 [4,1,0,0,3,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step249559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249560⟩, step249561⟩, True.intro⟩, True.intro⟩, step249562⟩, True.intro⟩, step249563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97224 : Forces 13 101 10 [4,1,0,0,3,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step162999
  decide +kernel

theorem step97225 : Forces 13 101 10 [4,1,0,0,3,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step97226 : Forces 13 101 10 [4,1,0,0,3,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step47361 : Forces 13 101 9 [4,1,0,0,3,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step97221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97222⟩, step97223⟩, True.intro⟩, step97224⟩, step97225⟩, True.intro⟩, step97226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20630 : Forces 13 101 8 [4,1,0,0,3,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step47355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47356⟩, step47357⟩, True.intro⟩, step47358⟩, step47359⟩, True.intro⟩, step47360⟩, True.intro⟩, step47361⟩, True.intro⟩
  decide +kernel

theorem step20631 : Forces 13 101 8 [4,1,0,0,3,0,0,0,7,6,0,2] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step47362 : Forces 13 101 9 [4,1,0,0,3,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47363 : Forces 13 101 9 [4,1,8,0,3,0,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47364 : Forces 13 101 9 [4,1,0,8,3,0,0,0,0,6,7,2] [] Required := by
  refine priced 9999 [(370,p 0x196534c831439882c518828c2),(741,p 0x195d344831439882c518828c2),(370,p 0x2689e318c)] ?_
  decide +kernel

theorem step47365 : Forces 13 101 9 [4,1,0,0,3,8,0,0,0,6,7,2] [] Required := by
  refine priced 20 [(1,p 0x195511ce60e728d1c318818c2),(3,p 0x154511ce60e728d1c318818c2),(4,p 0x1544739c58e18c4),(6,p 0x4210)] ?_
  decide +kernel

theorem step47366 : Forces 13 101 9 [4,1,0,0,3,0,8,0,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0x1964a41c890628f2c518828c2),(385,p 0x1544841c78e628b1c318818c2),(384,p 0x1544841c78c628b1c318818c2),(385,p 0xaa2420e3c631458e18c4)] ?_
  decide +kernel

theorem step163000 : Forces 13 101 11 [4,1,0,0,3,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163001 : Forces 13 101 11 [4,1,10,0,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step163002 : Forces 13 101 11 [4,1,0,10,3,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step163003 : Forces 13 101 11 [4,1,0,0,3,10,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step249564 : Forces 13 101 12 [4,1,0,0,3,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249565 : Forces 13 101 12 [4,1,11,0,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step249566 : Forces 13 101 12 [4,1,0,11,3,0,10,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step346625 : Forces 13 101 13 [4,1,0,0,3,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step346626 : Forces 13 101 13 [4,1,12,0,3,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step346627 : Forces 13 101 13 [4,1,0,12,3,11,10,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step346628 : Forces 13 101 13 [4,1,0,0,3,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249567 : Forces 13 101 12 [4,1,0,0,3,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step346625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346626⟩, step346627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249568 : Forces 13 101 12 [4,1,0,0,3,0,10,8,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163004 : Forces 13 101 11 [4,1,0,0,3,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step249564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249565⟩, step249566⟩, True.intro⟩, step249567⟩, True.intro⟩, True.intro⟩, step249568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163005 : Forces 13 101 11 [4,1,0,0,3,0,0,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97227 : Forces 13 101 10 [4,1,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step163000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163001⟩, step163002⟩, True.intro⟩, step163003⟩, step163004⟩, True.intro⟩, step163005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47367 : Forces 13 101 9 [4,1,0,0,3,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97227
  decide +kernel

theorem step47368 : Forces 13 101 9 [4,1,0,0,3,0,0,0,8,6,7,2] [] Required := by
  refine priced 5 [(1,p 0xaa678e628d24418818c2)] ?_
  decide +kernel

theorem step20632 : Forces 13 101 8 [4,1,0,0,3,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step47362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47363⟩, step47364⟩, True.intro⟩, step47365⟩, step47366⟩, step47367⟩, step47368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9236 : Forces 13 101 7 [4,1,0,0,3,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step20625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20626⟩, step20627⟩, True.intro⟩, step20628⟩, step20629⟩, step20630⟩, step20631⟩, True.intro⟩, step20632⟩, True.intro⟩
  decide +kernel

theorem step20633 : Forces 13 101 8 [4,1,0,0,3,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20634 : Forces 13 101 8 [4,1,7,0,3,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20635 : Forces 13 101 8 [4,1,0,7,3,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

end Pure13L101
