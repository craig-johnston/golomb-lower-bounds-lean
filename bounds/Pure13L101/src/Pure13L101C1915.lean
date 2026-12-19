import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46220 : Forces 13 101 9 [3,1,0,0,6,5,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46221 : Forces 13 101 9 [3,1,8,0,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 80 [(3,p 0x65964c4a0a92730939488e41872083902),(2,p 0x65964c4a0a92730939468c41862083102),(5,p 0xcaa4a524473982108),(15,p 0xcaa4a52)] ?_
  decide +kernel

theorem step46222 : Forces 13 101 9 [3,1,0,8,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46223 : Forces 13 101 9 [3,1,0,0,6,5,8,7,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46224 : Forces 13 101 9 [3,1,0,0,6,5,0,7,8,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a41528e612728f34618830c2),(1,p 0x659314918a41528e612728f34618828c2),(1,p 0x3252941ce70e18c4),(2,p 0x325294)] ?_
  decide +kernel

theorem step94825 : Forces 13 101 10 [3,1,0,0,6,5,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94826 : Forces 13 101 10 [3,1,9,0,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(385,p 0x3262d464c4a0a94730939478c41862083102),(384,p 0x3262d464a4a0990730839478c41862083102),(2308,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step94827 : Forces 13 101 10 [3,1,0,9,6,5,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94828 : Forces 13 101 10 [3,1,0,0,6,5,9,7,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94829 : Forces 13 101 10 [3,1,0,0,6,5,0,7,9,8,0,2] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step94830 : Forces 13 101 10 [3,1,0,0,6,5,0,7,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46225 : Forces 13 101 9 [3,1,0,0,6,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94826⟩, step94827⟩, True.intro⟩, True.intro⟩, step94828⟩, True.intro⟩, step94829⟩, True.intro⟩, step94830⟩, True.intro⟩
  decide +kernel

theorem step94831 : Forces 13 101 10 [3,1,0,0,6,5,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94832 : Forces 13 101 10 [3,1,9,0,6,5,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94833 : Forces 13 101 10 [3,1,0,9,6,5,0,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94834 : Forces 13 101 10 [3,1,0,0,6,5,9,7,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step339044 : Forces 13 101 13 [3,1,0,0,6,5,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step339045 : Forces 13 101 13 [3,1,12,0,6,5,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339046 : Forces 13 101 13 [3,1,0,12,6,5,0,7,9,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step398417 : Forces 13 101 14 [3,1,0,0,6,5,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398418 : Forces 13 101 14 [3,1,13,0,6,5,12,7,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398419 : Forces 13 101 14 [3,1,0,13,6,5,12,7,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step398420 : Forces 13 101 14 [3,1,0,0,6,5,12,7,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step339047 : Forces 13 101 13 [3,1,0,0,6,5,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step398417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398418⟩, step398419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398421 : Forces 13 101 14 [3,1,0,0,6,5,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443557 : Forces 13 101 16 [3,1,13,0,6,5,0,7,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443558 : Forces 13 101 16 [3,1,13,15,6,5,0,7,9,12,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step443559 : Forces 13 101 16 [3,1,13,0,6,5,15,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step430017 : Forces 13 101 15 [3,1,13,0,6,5,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step443557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443558⟩, True.intro⟩, True.intro⟩, step443559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398422 : Forces 13 101 14 [3,1,13,0,6,5,0,7,9,12,8,2] [] Required := by
  refine advance 1 3 ?_ step430017
  decide +kernel

theorem step398423 : Forces 13 101 14 [3,1,0,13,6,5,0,7,9,12,8,2] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step398424 : Forces 13 101 14 [3,1,0,0,6,5,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step339048 : Forces 13 101 13 [3,1,0,0,6,5,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step398421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398422⟩, step398423⟩, True.intro⟩, True.intro⟩, step398424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243266 : Forces 13 101 12 [3,1,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step339044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339045⟩, step339046⟩, True.intro⟩, True.intro⟩, step339047⟩, True.intro⟩, True.intro⟩, step339048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159222 : Forces 13 101 11 [3,1,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step243266
  decide +kernel

theorem step94835 : Forces 13 101 10 [3,1,0,0,6,5,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159222
  decide +kernel

theorem step339049 : Forces 13 101 13 [3,1,0,0,6,5,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step430018 : Forces 13 101 15 [3,1,12,0,6,5,0,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step430019 : Forces 13 101 15 [3,1,12,14,6,5,0,7,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step430020 : Forces 13 101 15 [3,1,12,0,6,5,14,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step443560 : Forces 13 101 16 [3,1,12,0,6,5,0,7,14,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443561 : Forces 13 101 16 [3,1,12,15,6,5,0,7,14,9,8,2] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step443562 : Forces 13 101 16 [3,1,12,0,6,5,15,7,14,9,8,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step430021 : Forces 13 101 15 [3,1,12,0,6,5,0,7,14,9,8,2] [] Required := by
  refine splitGap ?_ step443560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443561⟩, True.intro⟩, True.intro⟩, step443562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398425 : Forces 13 101 14 [3,1,12,0,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step430018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430019⟩, True.intro⟩, True.intro⟩, step430020⟩, True.intro⟩, step430021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339050 : Forces 13 101 13 [3,1,12,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step398425
  decide +kernel

theorem step339051 : Forces 13 101 13 [3,1,0,12,6,5,0,7,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step339052 : Forces 13 101 13 [3,1,0,0,6,5,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step339053 : Forces 13 101 13 [3,1,0,0,6,5,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243267 : Forces 13 101 12 [3,1,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step339049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339050⟩, step339051⟩, True.intro⟩, True.intro⟩, step339052⟩, True.intro⟩, step339053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159223 : Forces 13 101 11 [3,1,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step243267
  decide +kernel

theorem step94836 : Forces 13 101 10 [3,1,0,0,6,5,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159223
  decide +kernel

theorem step46226 : Forces 13 101 9 [3,1,0,0,6,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94832⟩, step94833⟩, True.intro⟩, True.intro⟩, step94834⟩, True.intro⟩, step94835⟩, step94836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20303 : Forces 13 101 8 [3,1,0,0,6,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46221⟩, step46222⟩, True.intro⟩, True.intro⟩, step46223⟩, True.intro⟩, step46224⟩, step46225⟩, step46226⟩, True.intro⟩
  decide +kernel

theorem step46227 : Forces 13 101 9 [3,1,0,0,6,5,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46228 : Forces 13 101 9 [3,1,8,0,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 10004 [(185,p 0x659314932a94730939478e41872083102),(371,p 0x659314932a94730939478c41862083102),(185,p 0x65931492a992730839478c41862083102),(1296,p 0x65529492239ce)] ?_
  decide +kernel

theorem step46229 : Forces 13 101 9 [3,1,0,8,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step94837 : Forces 13 101 10 [3,1,0,0,6,5,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94838 : Forces 13 101 10 [3,1,9,0,6,5,8,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94839 : Forces 13 101 10 [3,1,0,9,6,5,8,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step94840 : Forces 13 101 10 [3,1,0,0,6,5,8,9,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94841 : Forces 13 101 10 [3,1,0,0,6,5,8,0,7,9,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316932520e290612828f34618830c2),(555,p 0xc98b50c5a4990838d1c318818c2),(556,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step94842 : Forces 13 101 10 [3,1,0,0,6,5,8,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46230 : Forces 13 101 9 [3,1,0,0,6,5,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step94837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94838⟩, step94839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94840⟩, True.intro⟩, step94841⟩, step94842⟩, True.intro⟩
  decide +kernel

theorem step46231 : Forces 13 101 9 [3,1,0,0,6,5,0,8,7,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a41528e612728f34618830c2),(1,p 0x659314918a41528e612728f34618828c2),(1,p 0x3252941ce70e18c4),(2,p 0x325294)] ?_
  decide +kernel

theorem step94843 : Forces 13 101 10 [3,1,0,0,6,5,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94844 : Forces 13 101 10 [3,1,9,0,6,5,0,0,7,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94845 : Forces 13 101 10 [3,1,0,9,6,5,0,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step94846 : Forces 13 101 10 [3,1,0,0,6,5,9,0,7,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316932520e290612828f34618830c2),(555,p 0xc98b50c5a4990838d1c318818c2),(556,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step94847 : Forces 13 101 10 [3,1,0,0,6,5,0,9,7,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94848 : Forces 13 101 10 [3,1,0,0,6,5,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46232 : Forces 13 101 9 [3,1,0,0,6,5,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step94843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94844⟩, step94845⟩, True.intro⟩, True.intro⟩, step94846⟩, step94847⟩, True.intro⟩, True.intro⟩, step94848⟩, True.intro⟩
  decide +kernel

theorem step94849 : Forces 13 101 10 [3,1,0,0,6,5,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94850 : Forces 13 101 10 [3,1,9,0,6,5,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94851 : Forces 13 101 10 [3,1,0,9,6,5,0,0,7,0,8,2] [] Required := by
  refine priced 9999 [(417,p 0x19314932a94730939441c834618830c2),(416,p 0x19314932992730839439c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step339054 : Forces 13 101 13 [3,1,0,0,6,5,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step339055 : Forces 13 101 13 [3,1,12,0,6,5,9,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398426 : Forces 13 101 14 [3,1,0,12,6,5,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step398427 : Forces 13 101 14 [3,1,13,12,6,5,9,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398428 : Forces 13 101 14 [3,1,0,12,6,5,9,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step398429 : Forces 13 101 14 [3,1,0,12,6,5,9,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step339056 : Forces 13 101 13 [3,1,0,12,6,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step398426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398428⟩, True.intro⟩, step398429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398430 : Forces 13 101 14 [3,1,0,0,6,5,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398431 : Forces 13 101 14 [3,1,13,0,6,5,9,12,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step398432 : Forces 13 101 14 [3,1,0,13,6,5,9,12,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step398433 : Forces 13 101 14 [3,1,0,0,6,5,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step339057 : Forces 13 101 13 [3,1,0,0,6,5,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step398430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398431⟩, step398432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339058 : Forces 13 101 13 [3,1,0,0,6,5,9,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step243268 : Forces 13 101 12 [3,1,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step339054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339055⟩, step339056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339057⟩, True.intro⟩, step339058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159224 : Forces 13 101 11 [3,1,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step243268
  decide +kernel

theorem step94852 : Forces 13 101 10 [3,1,0,0,6,5,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159224
  decide +kernel

theorem step339059 : Forces 13 101 13 [3,1,0,0,6,5,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step339060 : Forces 13 101 13 [3,1,12,0,6,5,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339061 : Forces 13 101 13 [3,1,0,12,6,5,0,9,7,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step398434 : Forces 13 101 14 [3,1,0,0,6,5,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398435 : Forces 13 101 14 [3,1,13,0,6,5,12,9,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step398436 : Forces 13 101 14 [3,1,0,13,6,5,12,9,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step398437 : Forces 13 101 14 [3,1,0,0,6,5,12,9,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step339062 : Forces 13 101 13 [3,1,0,0,6,5,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step398434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398435⟩, step398436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398438 : Forces 13 101 14 [3,1,0,0,6,5,0,9,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443563 : Forces 13 101 16 [3,1,13,0,6,5,0,9,7,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443564 : Forces 13 101 16 [3,1,13,15,6,5,0,9,7,12,8,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step443565 : Forces 13 101 16 [3,1,13,0,6,5,15,9,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step430022 : Forces 13 101 15 [3,1,13,0,6,5,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step443563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443564⟩, True.intro⟩, True.intro⟩, step443565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398439 : Forces 13 101 14 [3,1,13,0,6,5,0,9,7,12,8,2] [] Required := by
  refine advance 1 3 ?_ step430022
  decide +kernel

theorem step398440 : Forces 13 101 14 [3,1,0,13,6,5,0,9,7,12,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step398441 : Forces 13 101 14 [3,1,0,0,6,5,13,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step339063 : Forces 13 101 13 [3,1,0,0,6,5,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step398438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398439⟩, step398440⟩, True.intro⟩, True.intro⟩, step398441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243269 : Forces 13 101 12 [3,1,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step339059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339060⟩, step339061⟩, True.intro⟩, True.intro⟩, step339062⟩, True.intro⟩, True.intro⟩, step339063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159225 : Forces 13 101 11 [3,1,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step243269
  decide +kernel

theorem step94853 : Forces 13 101 10 [3,1,0,0,6,5,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159225
  decide +kernel

theorem step94854 : Forces 13 101 10 [3,1,0,0,6,5,0,0,7,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46233 : Forces 13 101 9 [3,1,0,0,6,5,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94850⟩, step94851⟩, True.intro⟩, True.intro⟩, step94852⟩, step94853⟩, True.intro⟩, step94854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20304 : Forces 13 101 8 [3,1,0,0,6,5,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46228⟩, step46229⟩, True.intro⟩, True.intro⟩, step46230⟩, step46231⟩, True.intro⟩, step46232⟩, step46233⟩, True.intro⟩
  decide +kernel

theorem step46234 : Forces 13 101 9 [3,1,0,0,6,5,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46235 : Forces 13 101 9 [3,1,8,0,6,5,0,0,0,7,0,2] [] Required := by
  refine priced 10004 [(698,p 0x64c5a8cb2a92730839478c41862083102),(930,p 0x3262d45513c73982108),(349,p 0x316b2689e39cc),(116,p 0x9a239ce),(349,p 0x2239ce)] ?_
  decide +kernel

theorem step46236 : Forces 13 101 9 [3,1,0,8,6,5,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step46237 : Forces 13 101 9 [3,1,0,0,6,5,8,0,0,7,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step94855 : Forces 13 101 10 [3,1,0,0,6,5,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94856 : Forces 13 101 10 [3,1,9,0,6,5,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(385,p 0x3262d464c4a0a94730939478c41862083102),(384,p 0x3262d464a4a0990730839478c41862083102),(2308,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step94857 : Forces 13 101 10 [3,1,0,9,6,5,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94858 : Forces 13 101 10 [3,1,0,0,6,5,9,8,0,7,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94859 : Forces 13 101 10 [3,1,0,0,6,5,0,8,9,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94860 : Forces 13 101 10 [3,1,0,0,6,5,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46238 : Forces 13 101 9 [3,1,0,0,6,5,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94856⟩, step94857⟩, True.intro⟩, True.intro⟩, step94858⟩, True.intro⟩, step94859⟩, True.intro⟩, step94860⟩, True.intro⟩
  decide +kernel

theorem step94861 : Forces 13 101 10 [3,1,0,0,6,5,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94862 : Forces 13 101 10 [3,1,9,0,6,5,0,0,8,7,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94863 : Forces 13 101 10 [3,1,0,9,6,5,0,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step94864 : Forces 13 101 10 [3,1,0,0,6,5,9,0,8,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316932520e290612828f34618830c2),(555,p 0xc98b50c5a4990838d1c318818c2),(556,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step94865 : Forces 13 101 10 [3,1,0,0,6,5,0,9,8,7,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316918b41528e612728f34618830c2),(555,p 0x19316a18b4911ce60e728d1c318818c2),(556,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step94866 : Forces 13 101 10 [3,1,0,0,6,5,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46239 : Forces 13 101 9 [3,1,0,0,6,5,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94862⟩, step94863⟩, True.intro⟩, True.intro⟩, step94864⟩, step94865⟩, True.intro⟩, True.intro⟩, step94866⟩, True.intro⟩
  decide +kernel

theorem step94867 : Forces 13 101 10 [3,1,0,0,6,5,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step94868 : Forces 13 101 10 [3,1,9,0,6,5,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94869 : Forces 13 101 10 [3,1,0,9,6,5,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step94870 : Forces 13 101 10 [3,1,0,0,6,5,9,0,0,7,8,2] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step339064 : Forces 13 101 13 [3,1,0,0,6,5,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step339065 : Forces 13 101 13 [3,1,12,0,6,5,0,9,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step398442 : Forces 13 101 14 [3,1,0,12,6,5,0,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398443 : Forces 13 101 14 [3,1,13,12,6,5,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398444 : Forces 13 101 14 [3,1,0,12,6,5,13,9,0,7,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step430023 : Forces 13 101 15 [3,1,0,12,6,5,0,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step430024 : Forces 13 101 15 [3,1,14,12,6,5,0,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430025 : Forces 13 101 15 [3,1,0,12,6,5,14,9,13,7,8,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step398445 : Forces 13 101 14 [3,1,0,12,6,5,0,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step430023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339066 : Forces 13 101 13 [3,1,0,12,6,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step398442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398444⟩, True.intro⟩, step398445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339067 : Forces 13 101 13 [3,1,0,0,6,5,12,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step398446 : Forces 13 101 14 [3,1,0,0,6,5,0,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398447 : Forces 13 101 14 [3,1,13,0,6,5,0,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398448 : Forces 13 101 14 [3,1,0,13,6,5,0,9,12,7,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step398449 : Forces 13 101 14 [3,1,0,0,6,5,13,9,12,7,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step339068 : Forces 13 101 13 [3,1,0,0,6,5,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step398446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398447⟩, step398448⟩, True.intro⟩, True.intro⟩, step398449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243270 : Forces 13 101 12 [3,1,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step339064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339065⟩, step339066⟩, True.intro⟩, True.intro⟩, step339067⟩, True.intro⟩, step339068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159226 : Forces 13 101 11 [3,1,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step243270
  decide +kernel

theorem step94871 : Forces 13 101 10 [3,1,0,0,6,5,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159226
  decide +kernel

theorem step94872 : Forces 13 101 10 [3,1,0,0,6,5,0,0,9,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46240 : Forces 13 101 9 [3,1,0,0,6,5,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94868⟩, step94869⟩, True.intro⟩, True.intro⟩, step94870⟩, step94871⟩, step94872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20305 : Forces 13 101 8 [3,1,0,0,6,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46235⟩, step46236⟩, True.intro⟩, True.intro⟩, step46237⟩, step46238⟩, step46239⟩, True.intro⟩, step46240⟩, True.intro⟩
  decide +kernel

end Pure13L101
