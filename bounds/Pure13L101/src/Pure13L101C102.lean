import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23292 : Forces 13 101 9 [1,2,0,0,5,7,0,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step23293 : Forces 13 101 9 [1,2,8,0,5,7,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(725,p 0x65931492ea92730939478c41862083102),(289,p 0x32b94a4933c73982908),(580,p 0x195ca52499e39cc),(290,p 0x65729492239ce)] ?_
  decide +kernel

theorem step23294 : Forces 13 101 9 [1,2,0,8,5,7,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step52044 : Forces 13 101 10 [1,2,0,0,5,7,8,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52045 : Forces 13 101 10 [1,2,9,0,5,7,8,0,6,0,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52046 : Forces 13 101 10 [1,2,0,9,5,7,8,0,6,0,0,4] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step52047 : Forces 13 101 10 [1,2,0,0,5,7,8,9,6,0,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step52048 : Forces 13 101 10 [1,2,0,0,5,7,8,0,6,9,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103047 : Forces 13 101 11 [1,2,0,0,5,7,8,0,6,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103048 : Forces 13 101 11 [1,2,10,0,5,7,8,0,6,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103049 : Forces 13 101 11 [1,2,0,10,5,7,8,0,6,0,9,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step103050 : Forces 13 101 11 [1,2,0,0,5,7,8,10,6,0,9,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step168933 : Forces 13 101 12 [1,2,0,0,5,7,8,0,6,10,9,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step168934 : Forces 13 101 12 [1,2,11,0,5,7,8,0,6,10,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168935 : Forces 13 101 12 [1,2,0,11,5,7,8,0,6,10,9,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step168936 : Forces 13 101 12 [1,2,0,0,5,7,8,11,6,10,9,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step103051 : Forces 13 101 11 [1,2,0,0,5,7,8,0,6,10,9,4] [] Required := by
  refine splitGap ?_ step168933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168934⟩, step168935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52049 : Forces 13 101 10 [1,2,0,0,5,7,8,0,6,0,9,4] [] Required := by
  refine splitGap ?_ step103047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103048⟩, step103049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103050⟩, True.intro⟩, step103051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23295 : Forces 13 101 9 [1,2,0,0,5,7,8,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step52044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52045⟩, step52046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52047⟩, True.intro⟩, step52048⟩, step52049⟩, True.intro⟩
  decide +kernel

theorem step23296 : Forces 13 101 9 [1,2,0,0,5,7,0,8,6,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step52050 : Forces 13 101 10 [1,2,0,0,5,7,0,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52051 : Forces 13 101 10 [1,2,9,0,5,7,0,0,6,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52052 : Forces 13 101 10 [1,2,0,9,5,7,0,0,6,8,0,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step52053 : Forces 13 101 10 [1,2,0,0,5,7,9,0,6,8,0,4] [] Required := by
  refine priced 9998 [(533,p 0x3262d4316932520e290612828f34618830c2),(667,p 0xc98b50b5a4990838d1c318818c2),(267,p 0xc98b50b5a4990838b1c318818c2),(266,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step52054 : Forces 13 101 10 [1,2,0,0,5,7,0,9,6,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103052 : Forces 13 101 11 [1,2,0,0,5,7,0,0,6,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103053 : Forces 13 101 11 [1,2,10,0,5,7,0,0,6,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103054 : Forces 13 101 11 [1,2,0,10,5,7,0,0,6,8,9,4] [] Required := by
  refine priced 10002 [(667,p 0x32a92730939439c834618830c2),(666,p 0x1344739839ca1c318818c2)] ?_
  decide +kernel

theorem step103055 : Forces 13 101 11 [1,2,0,0,5,7,10,0,6,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103056 : Forces 13 101 11 [1,2,0,0,5,7,0,10,6,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step52055 : Forces 13 101 10 [1,2,0,0,5,7,0,0,6,8,9,4] [] Required := by
  refine splitGap ?_ step103052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103053⟩, step103054⟩, True.intro⟩, True.intro⟩, step103055⟩, step103056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23297 : Forces 13 101 9 [1,2,0,0,5,7,0,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step52050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52051⟩, step52052⟩, True.intro⟩, True.intro⟩, step52053⟩, step52054⟩, True.intro⟩, True.intro⟩, step52055⟩, True.intro⟩
  decide +kernel

theorem step23298 : Forces 13 101 9 [1,2,0,0,5,7,0,0,6,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10752 : Forces 13 101 8 [1,2,0,0,5,7,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23293⟩, step23294⟩, True.intro⟩, True.intro⟩, step23295⟩, step23296⟩, True.intro⟩, step23297⟩, step23298⟩, True.intro⟩
  decide +kernel

theorem step23299 : Forces 13 101 9 [1,2,0,0,5,0,7,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23300 : Forces 13 101 9 [1,2,8,0,5,0,7,0,6,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65931492a520e4c831468a41852082902),(741,p 0x65931492a4a0e44831468a41852082902),(1482,p 0xc94a508420318c),(370,p 0x5ca528318c)] ?_
  decide +kernel

theorem step23301 : Forces 13 101 9 [1,2,0,8,5,0,7,0,6,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step52056 : Forces 13 101 10 [1,2,0,0,5,8,7,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52057 : Forces 13 101 10 [1,2,9,0,5,8,7,0,6,0,0,4] [] Required := by
  refine priced 10007 [(556,p 0x32c98a495290712830941478e41872083902),(1111,p 0xcae52924c841c2108),(1111,p 0x1954a5244210)] ?_
  decide +kernel

theorem step52058 : Forces 13 101 10 [1,2,0,9,5,8,7,0,6,0,0,4] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step52059 : Forces 13 101 10 [1,2,0,0,5,8,7,9,6,0,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step52060 : Forces 13 101 10 [1,2,0,0,5,8,7,0,6,9,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step52061 : Forces 13 101 10 [1,2,0,0,5,8,7,0,6,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23302 : Forces 13 101 9 [1,2,0,0,5,8,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step52056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52057⟩, step52058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52059⟩, True.intro⟩, step52060⟩, step52061⟩, True.intro⟩
  decide +kernel

theorem step23303 : Forces 13 101 9 [1,2,0,0,5,0,7,8,6,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step52062 : Forces 13 101 10 [1,2,0,0,5,0,7,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52063 : Forces 13 101 10 [1,2,9,0,5,0,7,0,6,8,0,4] [] Required := by
  refine priced 10000 [(222,p 0x3262d431692e520e4c831468a41852082902),(889,p 0x3262d431692a520e44731468a41852082902),(1333,p 0x62d621081a318a),(223,p 0x18b588420318c)] ?_
  decide +kernel

theorem step52064 : Forces 13 101 10 [1,2,0,9,5,0,7,0,6,8,0,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step52065 : Forces 13 101 10 [1,2,0,0,5,9,7,0,6,8,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step52066 : Forces 13 101 10 [1,2,0,0,5,0,7,9,6,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103057 : Forces 13 101 11 [1,2,0,0,5,0,7,0,6,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103058 : Forces 13 101 11 [1,2,10,0,5,0,7,0,6,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103059 : Forces 13 101 11 [1,2,0,10,5,0,7,0,6,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step103060 : Forces 13 101 11 [1,2,0,0,5,10,7,0,6,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103061 : Forces 13 101 11 [1,2,0,0,5,0,7,10,6,8,9,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52067 : Forces 13 101 10 [1,2,0,0,5,0,7,0,6,8,9,4] [] Required := by
  refine splitGap ?_ step103057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103058⟩, step103059⟩, True.intro⟩, step103060⟩, True.intro⟩, step103061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23304 : Forces 13 101 9 [1,2,0,0,5,0,7,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step52062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52063⟩, step52064⟩, True.intro⟩, step52065⟩, True.intro⟩, step52066⟩, True.intro⟩, True.intro⟩, step52067⟩, True.intro⟩
  decide +kernel

theorem step52068 : Forces 13 101 10 [1,2,0,0,5,0,7,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52069 : Forces 13 101 10 [1,2,9,0,5,0,7,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52070 : Forces 13 101 10 [1,2,0,9,5,0,7,0,6,0,8,4] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step103062 : Forces 13 101 11 [1,2,0,0,5,9,7,0,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103063 : Forces 13 101 11 [1,2,10,0,5,9,7,0,6,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168937 : Forces 13 101 12 [1,2,0,10,5,9,7,0,6,0,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step168938 : Forces 13 101 12 [1,2,11,10,5,9,7,0,6,0,8,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step168939 : Forces 13 101 12 [1,2,0,10,5,9,7,11,6,0,8,4] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step350349 : Forces 13 101 14 [1,2,0,10,5,9,7,0,6,11,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350350 : Forces 13 101 14 [1,2,13,10,5,9,7,0,6,11,8,4] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step350351 : Forces 13 101 14 [1,2,0,10,5,9,7,13,6,11,8,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step256435 : Forces 13 101 13 [1,2,0,10,5,9,7,0,6,11,8,4] [] Required := by
  refine splitGap ?_ step350349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168940 : Forces 13 101 12 [1,2,0,10,5,9,7,0,6,11,8,4] [] Required := by
  refine advance 10 12 ?_ step256435
  decide +kernel

theorem step103064 : Forces 13 101 11 [1,2,0,10,5,9,7,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step168937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168939⟩, True.intro⟩, step168940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103065 : Forces 13 101 11 [1,2,0,0,5,9,7,10,6,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step103066 : Forces 13 101 11 [1,2,0,0,5,9,7,0,6,10,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step52071 : Forces 13 101 10 [1,2,0,0,5,9,7,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step103062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103063⟩, step103064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103065⟩, True.intro⟩, step103066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52072 : Forces 13 101 10 [1,2,0,0,5,0,7,9,6,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step103067 : Forces 13 101 11 [1,2,0,0,5,0,7,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103068 : Forces 13 101 11 [1,2,10,0,5,0,7,0,6,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103069 : Forces 13 101 11 [1,2,0,10,5,0,7,0,6,9,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step103070 : Forces 13 101 11 [1,2,0,0,5,10,7,0,6,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103071 : Forces 13 101 11 [1,2,0,0,5,0,7,10,6,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step52073 : Forces 13 101 10 [1,2,0,0,5,0,7,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step103067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103068⟩, step103069⟩, True.intro⟩, step103070⟩, True.intro⟩, step103071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23305 : Forces 13 101 9 [1,2,0,0,5,0,7,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step52068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52069⟩, step52070⟩, True.intro⟩, step52071⟩, True.intro⟩, step52072⟩, True.intro⟩, step52073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10753 : Forces 13 101 8 [1,2,0,0,5,0,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23300⟩, step23301⟩, True.intro⟩, step23302⟩, True.intro⟩, step23303⟩, True.intro⟩, step23304⟩, step23305⟩, True.intro⟩
  decide +kernel

theorem step10754 : Forces 13 101 8 [1,2,0,0,5,0,0,7,6,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step23306 : Forces 13 101 9 [1,2,0,0,5,0,0,0,6,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23307 : Forces 13 101 9 [1,2,8,0,5,0,0,0,6,7,0,4] [] Required := by
  refine priced 10001 [(741,p 0x64c5a862d265544731468a41852082902),(370,p 0x64c5a862d25513c731468a41852082902),(1852,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step23308 : Forces 13 101 9 [1,2,0,8,5,0,0,0,6,7,0,4] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step23309 : Forces 13 101 9 [1,2,0,0,5,8,0,0,6,7,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step52074 : Forces 13 101 10 [1,2,0,0,5,0,8,0,6,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52075 : Forces 13 101 10 [1,2,9,0,5,0,8,0,6,7,0,4] [] Required := by
  refine priced 10000 [(222,p 0x3262d431692e520e4c831468a41852082902),(889,p 0x3262d431692a520e44731468a41852082902),(1333,p 0x62d621081a318a),(223,p 0x18b588420318c)] ?_
  decide +kernel

theorem step52076 : Forces 13 101 10 [1,2,0,9,5,0,8,0,6,7,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step103072 : Forces 13 101 11 [1,2,0,0,5,9,8,0,6,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103073 : Forces 13 101 11 [1,2,10,0,5,9,8,0,6,7,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step103074 : Forces 13 101 11 [1,2,0,10,5,9,8,0,6,7,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103075 : Forces 13 101 11 [1,2,0,0,5,9,8,10,6,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step103076 : Forces 13 101 11 [1,2,0,0,5,9,8,0,6,7,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step52077 : Forces 13 101 10 [1,2,0,0,5,9,8,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step103072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103073⟩, step103074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103075⟩, True.intro⟩, True.intro⟩, step103076⟩, True.intro⟩
  decide +kernel

theorem step52078 : Forces 13 101 10 [1,2,0,0,5,0,8,9,6,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step52079 : Forces 13 101 10 [1,2,0,0,5,0,8,0,6,7,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step23310 : Forces 13 101 9 [1,2,0,0,5,0,8,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step52074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52075⟩, step52076⟩, True.intro⟩, step52077⟩, True.intro⟩, step52078⟩, True.intro⟩, True.intro⟩, step52079⟩, True.intro⟩
  decide +kernel

theorem step23311 : Forces 13 101 9 [1,2,0,0,5,0,0,8,6,7,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52080 : Forces 13 101 10 [1,2,0,0,5,0,0,0,6,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step52081 : Forces 13 101 10 [1,2,9,0,5,0,0,0,6,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52082 : Forces 13 101 10 [1,2,0,9,5,0,0,0,6,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x5d544731439882c518828c2),(1,p 0x2279a318a)] ?_
  decide +kernel

theorem step52083 : Forces 13 101 10 [1,2,0,0,5,9,0,0,6,7,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step103077 : Forces 13 101 11 [1,2,0,0,5,0,9,0,6,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103078 : Forces 13 101 11 [1,2,10,0,5,0,9,0,6,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103079 : Forces 13 101 11 [1,2,0,10,5,0,9,0,6,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103080 : Forces 13 101 11 [1,2,0,0,5,10,9,0,6,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step103081 : Forces 13 101 11 [1,2,0,0,5,0,9,10,6,7,8,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step52084 : Forces 13 101 10 [1,2,0,0,5,0,9,0,6,7,8,4] [] Required := by
  refine splitGap ?_ step103077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103078⟩, step103079⟩, True.intro⟩, step103080⟩, True.intro⟩, step103081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52085 : Forces 13 101 10 [1,2,0,0,5,0,0,9,6,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23312 : Forces 13 101 9 [1,2,0,0,5,0,0,0,6,7,8,4] [] Required := by
  refine splitGap ?_ step52080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52081⟩, step52082⟩, True.intro⟩, step52083⟩, step52084⟩, step52085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10755 : Forces 13 101 8 [1,2,0,0,5,0,0,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step23306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23307⟩, step23308⟩, True.intro⟩, step23309⟩, step23310⟩, step23311⟩, True.intro⟩, True.intro⟩, step23312⟩, True.intro⟩
  decide +kernel

end Pure13L101
