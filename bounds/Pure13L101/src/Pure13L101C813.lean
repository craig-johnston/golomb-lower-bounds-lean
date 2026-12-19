import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31960 : Forces 13 101 9 [1,3,0,0,5,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step31961 : Forces 13 101 9 [1,3,8,0,5,6,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step31962 : Forces 13 101 9 [1,3,0,8,5,6,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step67897 : Forces 13 101 10 [1,3,0,0,5,6,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step67898 : Forces 13 101 10 [1,3,9,0,5,6,8,0,7,0,0,2] [] Required := by
  refine priced 10000 [(536,p 0x32c98a499290714830941478e41862083102),(178,p 0x32c98a495250712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step67899 : Forces 13 101 10 [1,3,0,9,5,6,8,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step67900 : Forces 13 101 10 [1,3,0,0,5,6,8,9,7,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step124133 : Forces 13 101 11 [1,3,0,0,5,6,8,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124134 : Forces 13 101 11 [1,3,10,0,5,6,8,0,7,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step124135 : Forces 13 101 11 [1,3,0,10,5,6,8,0,7,9,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step124136 : Forces 13 101 11 [1,3,0,0,5,6,8,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124137 : Forces 13 101 11 [1,3,0,0,5,6,8,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step67901 : Forces 13 101 10 [1,3,0,0,5,6,8,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step124133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124134⟩, step124135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124136⟩, True.intro⟩, True.intro⟩, step124137⟩, True.intro⟩
  decide +kernel

theorem step67902 : Forces 13 101 10 [1,3,0,0,5,6,8,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31963 : Forces 13 101 9 [1,3,0,0,5,6,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67898⟩, step67899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67900⟩, True.intro⟩, step67901⟩, step67902⟩, True.intro⟩
  decide +kernel

theorem step67903 : Forces 13 101 10 [1,3,0,0,5,6,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step67904 : Forces 13 101 10 [1,3,9,0,5,6,0,8,7,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x32c98a48c520a92730939488e41862083102),(238,p 0x32c98a48c520990730839468c41862083102),(2143,p 0x64a52839ce)] ?_
  decide +kernel

theorem step67905 : Forces 13 101 10 [1,3,0,9,5,6,0,8,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step67906 : Forces 13 101 10 [1,3,0,0,5,6,9,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step124138 : Forces 13 101 11 [1,3,0,0,5,6,0,8,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124139 : Forces 13 101 11 [1,3,10,0,5,6,0,8,7,9,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124140 : Forces 13 101 11 [1,3,0,10,5,6,0,8,7,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124141 : Forces 13 101 11 [1,3,0,0,5,6,10,8,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step367743 : Forces 13 101 14 [1,3,0,0,5,6,0,8,7,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367744 : Forces 13 101 14 [1,3,13,0,5,6,0,8,7,9,10,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step367745 : Forces 13 101 14 [1,3,0,13,5,6,0,8,7,9,10,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step367746 : Forces 13 101 14 [1,3,0,0,5,6,13,8,7,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step287727 : Forces 13 101 13 [1,3,0,0,5,6,0,8,7,9,10,2] [] Required := by
  refine splitGap ?_ step367743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367744⟩, step367745⟩, True.intro⟩, True.intro⟩, step367746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198031 : Forces 13 101 12 [1,3,0,0,5,6,0,8,7,9,10,2] [] Required := by
  refine advance 10 12 ?_ step287727
  decide +kernel

theorem step124142 : Forces 13 101 11 [1,3,0,0,5,6,0,8,7,9,10,2] [] Required := by
  refine advance 4 6 ?_ step198031
  decide +kernel

theorem step67907 : Forces 13 101 10 [1,3,0,0,5,6,0,8,7,9,0,2] [] Required := by
  refine splitGap ?_ step124138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124139⟩, step124140⟩, True.intro⟩, True.intro⟩, step124141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124142⟩, True.intro⟩
  decide +kernel

theorem step67908 : Forces 13 101 10 [1,3,0,0,5,6,0,8,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31964 : Forces 13 101 9 [1,3,0,0,5,6,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step67903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67904⟩, step67905⟩, True.intro⟩, True.intro⟩, step67906⟩, True.intro⟩, True.intro⟩, step67907⟩, step67908⟩, True.intro⟩
  decide +kernel

theorem step67909 : Forces 13 101 10 [1,3,0,0,5,6,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step67910 : Forces 13 101 10 [1,3,9,0,5,6,0,0,7,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x3262d4316932a94730939478c41862083102),(476,p 0x3262d4316932992730839478c41862083102),(715,p 0x18b5913c73982108),(1428,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124143 : Forces 13 101 11 [1,3,0,9,5,6,0,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124144 : Forces 13 101 11 [1,3,10,9,5,6,0,0,7,8,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124145 : Forces 13 101 11 [1,3,0,9,5,6,10,0,7,8,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step124146 : Forces 13 101 11 [1,3,0,9,5,6,0,10,7,8,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124147 : Forces 13 101 11 [1,3,0,9,5,6,0,0,7,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step67911 : Forces 13 101 10 [1,3,0,9,5,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step124143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124145⟩, step124146⟩, True.intro⟩, True.intro⟩, step124147⟩, True.intro⟩
  decide +kernel

theorem step67912 : Forces 13 101 10 [1,3,0,0,5,6,9,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step124148 : Forces 13 101 11 [1,3,0,0,5,6,0,9,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124149 : Forces 13 101 11 [1,3,10,0,5,6,0,9,7,8,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124150 : Forces 13 101 11 [1,3,0,10,5,6,0,9,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124151 : Forces 13 101 11 [1,3,0,0,5,6,10,9,7,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step367747 : Forces 13 101 14 [1,3,0,0,5,6,0,9,7,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367748 : Forces 13 101 14 [1,3,13,0,5,6,0,9,7,8,10,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367749 : Forces 13 101 14 [1,3,0,13,5,6,0,9,7,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step367750 : Forces 13 101 14 [1,3,0,0,5,6,13,9,7,8,10,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step287728 : Forces 13 101 13 [1,3,0,0,5,6,0,9,7,8,10,2] [] Required := by
  refine splitGap ?_ step367747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367748⟩, step367749⟩, True.intro⟩, True.intro⟩, step367750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198032 : Forces 13 101 12 [1,3,0,0,5,6,0,9,7,8,10,2] [] Required := by
  refine advance 10 12 ?_ step287728
  decide +kernel

theorem step124152 : Forces 13 101 11 [1,3,0,0,5,6,0,9,7,8,10,2] [] Required := by
  refine advance 4 6 ?_ step198032
  decide +kernel

theorem step67913 : Forces 13 101 10 [1,3,0,0,5,6,0,9,7,8,0,2] [] Required := by
  refine splitGap ?_ step124148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124149⟩, step124150⟩, True.intro⟩, True.intro⟩, step124151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124152⟩, True.intro⟩
  decide +kernel

theorem step67914 : Forces 13 101 10 [1,3,0,0,5,6,0,0,7,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31965 : Forces 13 101 9 [1,3,0,0,5,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step67909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67910⟩, step67911⟩, True.intro⟩, True.intro⟩, step67912⟩, step67913⟩, True.intro⟩, True.intro⟩, step67914⟩, True.intro⟩
  decide +kernel

theorem step67915 : Forces 13 101 10 [1,3,0,0,5,6,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step67916 : Forces 13 101 10 [1,3,9,0,5,6,0,0,7,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932a92730939478c41862083102),(303,p 0x1931492688e730739478c41862083102),(151,p 0x529444739c2108),(3333,p 0x294a2239ce),(152,p 0xa5284210)] ?_
  decide +kernel

theorem step287729 : Forces 13 101 13 [1,3,0,9,5,6,0,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step287730 : Forces 13 101 13 [1,3,12,9,5,6,0,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step367751 : Forces 13 101 14 [1,3,0,9,5,6,12,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367752 : Forces 13 101 14 [1,3,13,9,5,6,12,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step367753 : Forces 13 101 14 [1,3,0,9,5,6,12,13,7,0,8,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step367754 : Forces 13 101 14 [1,3,0,9,5,6,12,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step287731 : Forces 13 101 13 [1,3,0,9,5,6,12,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step367751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367753⟩, True.intro⟩, step367754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287732 : Forces 13 101 13 [1,3,0,9,5,6,0,12,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step287733 : Forces 13 101 13 [1,3,0,9,5,6,0,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step198033 : Forces 13 101 12 [1,3,0,9,5,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step287729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287731⟩, step287732⟩, True.intro⟩, step287733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124153 : Forces 13 101 11 [1,3,0,9,5,6,0,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198033
  decide +kernel

theorem step67917 : Forces 13 101 10 [1,3,0,9,5,6,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124153
  decide +kernel

theorem step287734 : Forces 13 101 13 [1,3,0,0,5,6,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step287735 : Forces 13 101 13 [1,3,12,0,5,6,9,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step367755 : Forces 13 101 14 [1,3,0,12,5,6,9,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367756 : Forces 13 101 14 [1,3,13,12,5,6,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step367757 : Forces 13 101 14 [1,3,0,12,5,6,9,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step367758 : Forces 13 101 14 [1,3,0,12,5,6,9,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step287736 : Forces 13 101 13 [1,3,0,12,5,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step367755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367757⟩, True.intro⟩, step367758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367759 : Forces 13 101 14 [1,3,0,0,5,6,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413528 : Forces 13 101 15 [1,3,13,0,5,6,9,12,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413529 : Forces 13 101 15 [1,3,13,14,5,6,9,12,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step413530 : Forces 13 101 15 [1,3,13,0,5,6,9,12,7,14,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step367760 : Forces 13 101 14 [1,3,13,0,5,6,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step413528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413531 : Forces 13 101 15 [1,3,0,13,5,6,9,12,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413532 : Forces 13 101 15 [1,3,14,13,5,6,9,12,7,0,8,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step413533 : Forces 13 101 15 [1,3,0,13,5,6,9,12,7,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step367761 : Forces 13 101 14 [1,3,0,13,5,6,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step413531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367762 : Forces 13 101 14 [1,3,0,0,5,6,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step287737 : Forces 13 101 13 [1,3,0,0,5,6,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step367759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367760⟩, step367761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287738 : Forces 13 101 13 [1,3,0,0,5,6,9,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step198034 : Forces 13 101 12 [1,3,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step287734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287735⟩, step287736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287737⟩, True.intro⟩, step287738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124154 : Forces 13 101 11 [1,3,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198034
  decide +kernel

theorem step67918 : Forces 13 101 10 [1,3,0,0,5,6,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124154
  decide +kernel

theorem step287739 : Forces 13 101 13 [1,3,0,0,5,6,0,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step287740 : Forces 13 101 13 [1,3,12,0,5,6,0,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367763 : Forces 13 101 14 [1,3,0,12,5,6,0,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367764 : Forces 13 101 14 [1,3,13,12,5,6,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367765 : Forces 13 101 14 [1,3,0,12,5,6,13,9,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step367766 : Forces 13 101 14 [1,3,0,12,5,6,0,9,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step287741 : Forces 13 101 13 [1,3,0,12,5,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step367763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367765⟩, True.intro⟩, True.intro⟩, step367766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367767 : Forces 13 101 14 [1,3,0,0,5,6,12,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step367768 : Forces 13 101 14 [1,3,13,0,5,6,12,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367769 : Forces 13 101 14 [1,3,0,13,5,6,12,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step367770 : Forces 13 101 14 [1,3,0,0,5,6,12,9,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step287742 : Forces 13 101 13 [1,3,0,0,5,6,12,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step367767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367768⟩, step367769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367771 : Forces 13 101 14 [1,3,0,0,5,6,0,9,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367772 : Forces 13 101 14 [1,3,13,0,5,6,0,9,7,12,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step413534 : Forces 13 101 15 [1,3,0,13,5,6,0,9,7,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413535 : Forces 13 101 15 [1,3,14,13,5,6,0,9,7,12,8,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step413536 : Forces 13 101 15 [1,3,0,13,5,6,14,9,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367773 : Forces 13 101 14 [1,3,0,13,5,6,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step413534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367774 : Forces 13 101 14 [1,3,0,0,5,6,13,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step287743 : Forces 13 101 13 [1,3,0,0,5,6,0,9,7,12,8,2] [] Required := by
  refine splitGap ?_ step367771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367772⟩, step367773⟩, True.intro⟩, True.intro⟩, step367774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198035 : Forces 13 101 12 [1,3,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step287739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287740⟩, step287741⟩, True.intro⟩, True.intro⟩, step287742⟩, True.intro⟩, True.intro⟩, step287743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124155 : Forces 13 101 11 [1,3,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198035
  decide +kernel

theorem step67919 : Forces 13 101 10 [1,3,0,0,5,6,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124155
  decide +kernel

theorem step287744 : Forces 13 101 13 [1,3,0,0,5,6,0,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step287745 : Forces 13 101 13 [1,3,12,0,5,6,0,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step287746 : Forces 13 101 13 [1,3,0,12,5,6,0,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287747 : Forces 13 101 13 [1,3,0,0,5,6,12,0,7,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step287748 : Forces 13 101 13 [1,3,0,0,5,6,0,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198036 : Forces 13 101 12 [1,3,0,0,5,6,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step287744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287745⟩, step287746⟩, True.intro⟩, True.intro⟩, step287747⟩, step287748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124156 : Forces 13 101 11 [1,3,0,0,5,6,0,0,7,9,8,2] [] Required := by
  refine advance 4 6 ?_ step198036
  decide +kernel

theorem step67920 : Forces 13 101 10 [1,3,0,0,5,6,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124156
  decide +kernel

theorem step31966 : Forces 13 101 9 [1,3,0,0,5,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67916⟩, step67917⟩, True.intro⟩, True.intro⟩, step67918⟩, step67919⟩, True.intro⟩, step67920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14400 : Forces 13 101 8 [1,3,0,0,5,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step31960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31961⟩, step31962⟩, True.intro⟩, True.intro⟩, step31963⟩, step31964⟩, True.intro⟩, step31965⟩, step31966⟩, True.intro⟩
  decide +kernel

theorem step31967 : Forces 13 101 9 [1,3,0,0,5,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step31968 : Forces 13 101 9 [1,3,8,0,5,6,0,0,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step67921 : Forces 13 101 10 [1,3,0,8,5,6,0,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step67922 : Forces 13 101 10 [1,3,9,8,5,6,0,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step67923 : Forces 13 101 10 [1,3,0,8,5,6,9,0,0,7,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67924 : Forces 13 101 10 [1,3,0,8,5,6,0,9,0,7,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step124157 : Forces 13 101 11 [1,3,0,8,5,6,0,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124158 : Forces 13 101 11 [1,3,10,8,5,6,0,0,9,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124159 : Forces 13 101 11 [1,3,0,8,5,6,10,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124160 : Forces 13 101 11 [1,3,0,8,5,6,0,10,9,7,0,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step124161 : Forces 13 101 11 [1,3,0,8,5,6,0,0,9,7,10,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step67925 : Forces 13 101 10 [1,3,0,8,5,6,0,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124159⟩, step124160⟩, True.intro⟩, True.intro⟩, step124161⟩, True.intro⟩
  decide +kernel

theorem step67926 : Forces 13 101 10 [1,3,0,8,5,6,0,0,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31969 : Forces 13 101 9 [1,3,0,8,5,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67923⟩, step67924⟩, step67925⟩, True.intro⟩, step67926⟩, True.intro⟩
  decide +kernel

theorem step67927 : Forces 13 101 10 [1,3,0,0,5,6,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step67928 : Forces 13 101 10 [1,3,9,0,5,6,8,0,0,7,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d4659290714830a41478e41872083902),(1363,p 0xc98b51544841c2908),(909,p 0x2d6b264210)] ?_
  decide +kernel

theorem step67929 : Forces 13 101 10 [1,3,0,9,5,6,8,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step67930 : Forces 13 101 10 [1,3,0,0,5,6,8,9,0,7,0,2] [] Required := by
  refine priced 10001 [(274,p 0x3262d464c4a0624e29261492913c718838c2),(68,p 0xc98b519292812938d1c318818c2),(1713,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step124162 : Forces 13 101 11 [1,3,0,0,5,6,8,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124163 : Forces 13 101 11 [1,3,10,0,5,6,8,0,9,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step124164 : Forces 13 101 11 [1,3,0,10,5,6,8,0,9,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step124165 : Forces 13 101 11 [1,3,0,0,5,6,8,10,9,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step124166 : Forces 13 101 11 [1,3,0,0,5,6,8,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step67931 : Forces 13 101 10 [1,3,0,0,5,6,8,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step124162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124163⟩, step124164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124165⟩, True.intro⟩, True.intro⟩, step124166⟩, True.intro⟩
  decide +kernel

theorem step67932 : Forces 13 101 10 [1,3,0,0,5,6,8,0,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31970 : Forces 13 101 9 [1,3,0,0,5,6,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67928⟩, step67929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67930⟩, step67931⟩, True.intro⟩, step67932⟩, True.intro⟩
  decide +kernel

theorem step67933 : Forces 13 101 10 [1,3,0,0,5,6,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124167 : Forces 13 101 11 [1,3,9,0,5,6,0,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step124168 : Forces 13 101 11 [1,3,9,10,5,6,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step124169 : Forces 13 101 11 [1,3,9,0,5,6,10,8,0,7,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a326250292714930949488e41862083102),(909,p 0x3262d45494a02908),(1363,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step124170 : Forces 13 101 11 [1,3,9,0,5,6,0,8,10,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124171 : Forces 13 101 11 [1,3,9,0,5,6,0,8,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step67934 : Forces 13 101 10 [1,3,9,0,5,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step124167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124168⟩, True.intro⟩, True.intro⟩, step124169⟩, True.intro⟩, step124170⟩, True.intro⟩, step124171⟩, True.intro⟩
  decide +kernel

theorem step67935 : Forces 13 101 10 [1,3,0,9,5,6,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step67936 : Forces 13 101 10 [1,3,0,0,5,6,9,8,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step124172 : Forces 13 101 11 [1,3,0,0,5,6,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124173 : Forces 13 101 11 [1,3,10,0,5,6,0,8,9,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124174 : Forces 13 101 11 [1,3,0,10,5,6,0,8,9,7,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124175 : Forces 13 101 11 [1,3,0,0,5,6,10,8,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124176 : Forces 13 101 11 [1,3,0,0,5,6,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67937 : Forces 13 101 10 [1,3,0,0,5,6,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step124172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124173⟩, step124174⟩, True.intro⟩, True.intro⟩, step124175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124176⟩, True.intro⟩
  decide +kernel

theorem step67938 : Forces 13 101 10 [1,3,0,0,5,6,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31971 : Forces 13 101 9 [1,3,0,0,5,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step67933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67934⟩, step67935⟩, True.intro⟩, True.intro⟩, step67936⟩, True.intro⟩, step67937⟩, True.intro⟩, step67938⟩, True.intro⟩
  decide +kernel

theorem step67939 : Forces 13 101 10 [1,3,0,0,5,6,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step67940 : Forces 13 101 10 [1,3,9,0,5,6,0,0,8,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316932a92730839478c41862083102),(185,p 0xc98b5113c73982908),(555,p 0xc5ac89e39cc),(1112,p 0x316b2239ce)] ?_
  decide +kernel

theorem step124177 : Forces 13 101 11 [1,3,0,9,5,6,0,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124178 : Forces 13 101 11 [1,3,10,9,5,6,0,0,8,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124179 : Forces 13 101 11 [1,3,0,9,5,6,10,0,8,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step124180 : Forces 13 101 11 [1,3,0,9,5,6,0,10,8,7,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step367775 : Forces 13 101 14 [1,3,0,9,5,6,0,0,8,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step367776 : Forces 13 101 14 [1,3,13,9,5,6,0,0,8,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367777 : Forces 13 101 14 [1,3,0,9,5,6,13,0,8,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step445861 : Forces 13 101 17 [1,3,0,9,5,6,0,13,8,7,10,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step445862 : Forces 13 101 17 [1,3,16,9,5,6,0,13,8,7,10,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step445863 : Forces 13 101 17 [1,3,0,9,5,6,16,13,8,7,10,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step436186 : Forces 13 101 16 [1,3,0,9,5,6,0,13,8,7,10,2] [] Required := by
  refine splitGap ?_ step445861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413537 : Forces 13 101 15 [1,3,0,9,5,6,0,13,8,7,10,2] [] Required := by
  refine advance 8 10 ?_ step436186
  decide +kernel

theorem step367778 : Forces 13 101 14 [1,3,0,9,5,6,0,13,8,7,10,2] [] Required := by
  refine advance 3 5 ?_ step413537
  decide +kernel

theorem step287749 : Forces 13 101 13 [1,3,0,9,5,6,0,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step367775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367777⟩, step367778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198037 : Forces 13 101 12 [1,3,0,9,5,6,0,0,8,7,10,2] [] Required := by
  refine advance 10 12 ?_ step287749
  decide +kernel

theorem step124181 : Forces 13 101 11 [1,3,0,9,5,6,0,0,8,7,10,2] [] Required := by
  refine advance 4 6 ?_ step198037
  decide +kernel

theorem step67941 : Forces 13 101 10 [1,3,0,9,5,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step124177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124179⟩, step124180⟩, True.intro⟩, True.intro⟩, step124181⟩, True.intro⟩
  decide +kernel

theorem step67942 : Forces 13 101 10 [1,3,0,0,5,6,9,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step124182 : Forces 13 101 11 [1,3,0,0,5,6,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124183 : Forces 13 101 11 [1,3,10,0,5,6,0,9,8,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124184 : Forces 13 101 11 [1,3,0,10,5,6,0,9,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124185 : Forces 13 101 11 [1,3,0,0,5,6,10,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124186 : Forces 13 101 11 [1,3,0,0,5,6,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67943 : Forces 13 101 10 [1,3,0,0,5,6,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step124182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124183⟩, step124184⟩, True.intro⟩, True.intro⟩, step124185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124186⟩, True.intro⟩
  decide +kernel

theorem step67944 : Forces 13 101 10 [1,3,0,0,5,6,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31972 : Forces 13 101 9 [1,3,0,0,5,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step67939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67940⟩, step67941⟩, True.intro⟩, True.intro⟩, step67942⟩, step67943⟩, True.intro⟩, True.intro⟩, step67944⟩, True.intro⟩
  decide +kernel

theorem step67945 : Forces 13 101 10 [1,3,0,0,5,6,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step67946 : Forces 13 101 10 [1,3,9,0,5,6,0,0,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step287750 : Forces 13 101 13 [1,3,0,9,5,6,0,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step287751 : Forces 13 101 13 [1,3,12,9,5,6,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287752 : Forces 13 101 13 [1,3,0,9,5,6,12,0,0,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a42101c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step367779 : Forces 13 101 14 [1,3,0,9,5,6,0,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step367780 : Forces 13 101 14 [1,3,13,9,5,6,0,12,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step445864 : Forces 13 101 17 [1,3,0,9,5,6,13,12,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445865 : Forces 13 101 17 [1,3,16,9,5,6,13,12,0,7,8,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step445866 : Forces 13 101 17 [1,3,0,9,5,6,13,12,16,7,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step436187 : Forces 13 101 16 [1,3,0,9,5,6,13,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step445864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413538 : Forces 13 101 15 [1,3,0,9,5,6,13,12,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step436187
  decide +kernel

theorem step367781 : Forces 13 101 14 [1,3,0,9,5,6,13,12,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step413538
  decide +kernel

theorem step367782 : Forces 13 101 14 [1,3,0,9,5,6,0,12,13,7,8,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step287753 : Forces 13 101 13 [1,3,0,9,5,6,0,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step367779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367781⟩, True.intro⟩, step367782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287754 : Forces 13 101 13 [1,3,0,9,5,6,0,0,12,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x89e39cc1c318818c2),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step198038 : Forces 13 101 12 [1,3,0,9,5,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step287750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287752⟩, step287753⟩, step287754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124187 : Forces 13 101 11 [1,3,0,9,5,6,0,0,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step198038
  decide +kernel

theorem step67947 : Forces 13 101 10 [1,3,0,9,5,6,0,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124187
  decide +kernel

theorem step67948 : Forces 13 101 10 [1,3,0,0,5,6,9,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step287755 : Forces 13 101 13 [1,3,0,0,5,6,0,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step287756 : Forces 13 101 13 [1,3,12,0,5,6,0,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step287757 : Forces 13 101 13 [1,3,0,12,5,6,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367783 : Forces 13 101 14 [1,3,0,0,5,6,12,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step367784 : Forces 13 101 14 [1,3,13,0,5,6,12,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367785 : Forces 13 101 14 [1,3,0,13,5,6,12,9,0,7,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step413539 : Forces 13 101 15 [1,3,0,0,5,6,12,9,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step413540 : Forces 13 101 15 [1,3,14,0,5,6,12,9,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413541 : Forces 13 101 15 [1,3,0,14,5,6,12,9,13,7,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step367786 : Forces 13 101 14 [1,3,0,0,5,6,12,9,13,7,8,2] [] Required := by
  refine splitGap ?_ step413539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413540⟩, step413541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287758 : Forces 13 101 13 [1,3,0,0,5,6,12,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step367783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367784⟩, step367785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367787 : Forces 13 101 14 [1,3,0,0,5,6,0,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367788 : Forces 13 101 14 [1,3,13,0,5,6,0,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413542 : Forces 13 101 15 [1,3,0,13,5,6,0,9,12,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413543 : Forces 13 101 15 [1,3,14,13,5,6,0,9,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413544 : Forces 13 101 15 [1,3,0,13,5,6,14,9,12,7,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367789 : Forces 13 101 14 [1,3,0,13,5,6,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step413542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367790 : Forces 13 101 14 [1,3,0,0,5,6,13,9,12,7,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step287759 : Forces 13 101 13 [1,3,0,0,5,6,0,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step367787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367788⟩, step367789⟩, True.intro⟩, True.intro⟩, step367790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198039 : Forces 13 101 12 [1,3,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step287755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287756⟩, step287757⟩, True.intro⟩, True.intro⟩, step287758⟩, True.intro⟩, step287759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124188 : Forces 13 101 11 [1,3,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step198039
  decide +kernel

theorem step67949 : Forces 13 101 10 [1,3,0,0,5,6,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step124188
  decide +kernel

theorem step67950 : Forces 13 101 10 [1,3,0,0,5,6,0,0,9,7,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step31973 : Forces 13 101 9 [1,3,0,0,5,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67946⟩, step67947⟩, True.intro⟩, True.intro⟩, step67948⟩, step67949⟩, step67950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14401 : Forces 13 101 8 [1,3,0,0,5,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step31967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31968⟩, step31969⟩, True.intro⟩, True.intro⟩, step31970⟩, step31971⟩, step31972⟩, True.intro⟩, step31973⟩, True.intro⟩
  decide +kernel

end Pure13L101
