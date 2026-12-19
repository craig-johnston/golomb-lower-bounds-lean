import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44143 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44144 : Forces 13 101 9 [2,1,8,0,0,7,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154554 : Forces 13 101 11 [2,1,0,8,0,7,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154555 : Forces 13 101 11 [2,1,10,8,0,7,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step236228 : Forces 13 101 12 [2,1,0,8,10,7,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236229 : Forces 13 101 12 [2,1,11,8,10,7,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step236230 : Forces 13 101 12 [2,1,0,8,10,7,6,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236231 : Forces 13 101 12 [2,1,0,8,10,7,6,0,11,0,4,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step331834 : Forces 13 101 13 [2,1,0,8,10,7,6,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331835 : Forces 13 101 13 [2,1,12,8,10,7,6,0,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331836 : Forces 13 101 13 [2,1,0,8,10,7,6,12,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331837 : Forces 13 101 13 [2,1,0,8,10,7,6,0,12,11,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step236232 : Forces 13 101 12 [2,1,0,8,10,7,6,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step331834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331836⟩, step331837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154556 : Forces 13 101 11 [2,1,0,8,10,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236230⟩, step236231⟩, step236232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236233 : Forces 13 101 12 [2,1,0,8,0,7,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236234 : Forces 13 101 12 [2,1,11,8,0,7,6,10,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step331838 : Forces 13 101 13 [2,1,0,8,11,7,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331839 : Forces 13 101 13 [2,1,12,8,11,7,6,10,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step331840 : Forces 13 101 13 [2,1,0,8,11,7,6,10,12,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331841 : Forces 13 101 13 [2,1,0,8,11,7,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236235 : Forces 13 101 12 [2,1,0,8,11,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step331838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331840⟩, step331841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331842 : Forces 13 101 13 [2,1,0,8,0,7,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331843 : Forces 13 101 13 [2,1,12,8,0,7,6,10,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step331844 : Forces 13 101 13 [2,1,0,8,12,7,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331845 : Forces 13 101 13 [2,1,0,8,0,7,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236236 : Forces 13 101 12 [2,1,0,8,0,7,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331843⟩, True.intro⟩, step331844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331846 : Forces 13 101 13 [2,1,0,8,0,7,6,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331847 : Forces 13 101 13 [2,1,12,8,0,7,6,10,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331848 : Forces 13 101 13 [2,1,0,8,12,7,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331849 : Forces 13 101 13 [2,1,0,8,0,7,6,10,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step236237 : Forces 13 101 12 [2,1,0,8,0,7,6,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step331846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331847⟩, True.intro⟩, step331848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154557 : Forces 13 101 11 [2,1,0,8,0,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step236233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236234⟩, True.intro⟩, step236235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236236⟩, step236237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236238 : Forces 13 101 12 [2,1,0,8,0,7,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236239 : Forces 13 101 12 [2,1,11,8,0,7,6,0,10,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step236240 : Forces 13 101 12 [2,1,0,8,11,7,6,0,10,0,4,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step331850 : Forces 13 101 13 [2,1,0,8,0,7,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331851 : Forces 13 101 13 [2,1,12,8,0,7,6,11,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step331852 : Forces 13 101 13 [2,1,0,8,12,7,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331853 : Forces 13 101 13 [2,1,0,8,0,7,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236241 : Forces 13 101 12 [2,1,0,8,0,7,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331851⟩, True.intro⟩, step331852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236242 : Forces 13 101 12 [2,1,0,8,0,7,6,0,10,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154558 : Forces 13 101 11 [2,1,0,8,0,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236239⟩, True.intro⟩, step236240⟩, True.intro⟩, True.intro⟩, step236241⟩, True.intro⟩, step236242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236243 : Forces 13 101 12 [2,1,0,8,0,7,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step236244 : Forces 13 101 12 [2,1,11,8,0,7,6,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step236245 : Forces 13 101 12 [2,1,0,8,11,7,6,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step331854 : Forces 13 101 13 [2,1,0,8,0,7,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331855 : Forces 13 101 13 [2,1,12,8,0,7,6,11,0,10,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331856 : Forces 13 101 13 [2,1,0,8,12,7,6,11,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331857 : Forces 13 101 13 [2,1,0,8,0,7,6,11,12,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step236246 : Forces 13 101 12 [2,1,0,8,0,7,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step331854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331855⟩, True.intro⟩, step331856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236247 : Forces 13 101 12 [2,1,0,8,0,7,6,0,11,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step154559 : Forces 13 101 11 [2,1,0,8,0,7,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step236243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236244⟩, True.intro⟩, step236245⟩, True.intro⟩, True.intro⟩, step236246⟩, step236247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91211 : Forces 13 101 10 [2,1,0,8,0,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154555⟩, True.intro⟩, step154556⟩, True.intro⟩, True.intro⟩, step154557⟩, step154558⟩, step154559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44145 : Forces 13 101 9 [2,1,0,8,0,7,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91211
  decide +kernel

theorem step154560 : Forces 13 101 11 [2,1,0,0,8,7,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154561 : Forces 13 101 11 [2,1,10,0,8,7,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step236248 : Forces 13 101 12 [2,1,0,10,8,7,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236249 : Forces 13 101 12 [2,1,11,10,8,7,6,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step236250 : Forces 13 101 12 [2,1,0,10,8,7,6,11,0,0,4,5] [] Required := by
  refine priced 10003 [(278,p 0xcb2625031271693094944a483c718838c2),(555,p 0x195c94a04a4e24418820c2),(834,p 0xcaa4a501c318818c2)] ?_
  decide +kernel

theorem step331858 : Forces 13 101 13 [2,1,0,10,8,7,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331859 : Forces 13 101 13 [2,1,12,10,8,7,6,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331860 : Forces 13 101 13 [2,1,0,10,8,7,6,12,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331861 : Forces 13 101 13 [2,1,0,10,8,7,6,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step236251 : Forces 13 101 12 [2,1,0,10,8,7,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331860⟩, True.intro⟩, step331861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236252 : Forces 13 101 12 [2,1,0,10,8,7,6,0,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154562 : Forces 13 101 11 [2,1,0,10,8,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236250⟩, step236251⟩, step236252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154563 : Forces 13 101 11 [2,1,0,0,8,7,6,10,0,0,4,5] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236253 : Forces 13 101 12 [2,1,0,0,8,7,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236254 : Forces 13 101 12 [2,1,11,0,8,7,6,0,10,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step331862 : Forces 13 101 13 [2,1,0,11,8,7,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331863 : Forces 13 101 13 [2,1,12,11,8,7,6,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331864 : Forces 13 101 13 [2,1,0,11,8,7,6,12,10,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331865 : Forces 13 101 13 [2,1,0,11,8,7,6,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step236255 : Forces 13 101 12 [2,1,0,11,8,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331864⟩, True.intro⟩, step331865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236256 : Forces 13 101 12 [2,1,0,0,8,7,6,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step236257 : Forces 13 101 12 [2,1,0,0,8,7,6,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154564 : Forces 13 101 11 [2,1,0,0,8,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236254⟩, step236255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236256⟩, True.intro⟩, step236257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154565 : Forces 13 101 11 [2,1,0,0,8,7,6,0,0,10,4,5] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step91212 : Forces 13 101 10 [2,1,0,0,8,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154561⟩, step154562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154563⟩, step154564⟩, step154565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44146 : Forces 13 101 9 [2,1,0,0,8,7,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91212
  decide +kernel

theorem step154566 : Forces 13 101 11 [2,1,0,0,0,7,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154567 : Forces 13 101 11 [2,1,10,0,0,7,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step236258 : Forces 13 101 12 [2,1,0,10,0,7,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236259 : Forces 13 101 12 [2,1,11,10,0,7,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236260 : Forces 13 101 12 [2,1,0,10,11,7,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step236261 : Forces 13 101 12 [2,1,0,10,0,7,6,8,11,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step331866 : Forces 13 101 13 [2,1,0,10,0,7,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331867 : Forces 13 101 13 [2,1,12,10,0,7,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step448895 : Forces 13 101 17 [2,1,0,10,12,7,6,8,0,11,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448896 : Forces 13 101 17 [2,1,16,10,12,7,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step448897 : Forces 13 101 17 [2,1,0,10,12,7,6,8,16,11,4,5] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step443149 : Forces 13 101 16 [2,1,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step448895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428894 : Forces 13 101 15 [2,1,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 9 11 ?_ step443149
  decide +kernel

theorem step395558 : Forces 13 101 14 [2,1,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 6 8 ?_ step428894
  decide +kernel

theorem step331868 : Forces 13 101 13 [2,1,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 5 7 ?_ step395558
  decide +kernel

theorem step331869 : Forces 13 101 13 [2,1,0,10,0,7,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236262 : Forces 13 101 12 [2,1,0,10,0,7,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331867⟩, True.intro⟩, step331868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154568 : Forces 13 101 11 [2,1,0,10,0,7,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step236258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236259⟩, True.intro⟩, step236260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236261⟩, step236262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154569 : Forces 13 101 11 [2,1,0,0,10,7,6,8,0,0,4,5] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step154570 : Forces 13 101 11 [2,1,0,0,0,7,6,8,10,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x325a9244d24418820c2)] ?_
  decide +kernel

theorem step154571 : Forces 13 101 11 [2,1,0,0,0,7,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91213 : Forces 13 101 10 [2,1,0,0,0,7,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154567⟩, step154568⟩, step154569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154570⟩, step154571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44147 : Forces 13 101 9 [2,1,0,0,0,7,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91213
  decide +kernel

theorem step154572 : Forces 13 101 11 [2,1,0,0,0,7,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154573 : Forces 13 101 11 [2,1,10,0,0,7,6,0,8,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step236263 : Forces 13 101 12 [2,1,0,10,0,7,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236264 : Forces 13 101 12 [2,1,11,10,0,7,6,0,8,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step331870 : Forces 13 101 13 [2,1,0,10,11,7,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331871 : Forces 13 101 13 [2,1,12,10,11,7,6,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331872 : Forces 13 101 13 [2,1,0,10,11,7,6,12,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331873 : Forces 13 101 13 [2,1,0,10,11,7,6,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236265 : Forces 13 101 12 [2,1,0,10,11,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331872⟩, True.intro⟩, step331873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236266 : Forces 13 101 12 [2,1,0,10,0,7,6,11,8,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step236267 : Forces 13 101 12 [2,1,0,10,0,7,6,0,8,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154574 : Forces 13 101 11 [2,1,0,10,0,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236264⟩, True.intro⟩, step236265⟩, True.intro⟩, True.intro⟩, step236266⟩, True.intro⟩, step236267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236268 : Forces 13 101 12 [2,1,0,0,10,7,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236269 : Forces 13 101 12 [2,1,11,0,10,7,6,0,8,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step331874 : Forces 13 101 13 [2,1,0,11,10,7,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331875 : Forces 13 101 13 [2,1,12,11,10,7,6,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step331876 : Forces 13 101 13 [2,1,0,11,10,7,6,12,8,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331877 : Forces 13 101 13 [2,1,0,11,10,7,6,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236270 : Forces 13 101 12 [2,1,0,11,10,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331876⟩, True.intro⟩, step331877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236271 : Forces 13 101 12 [2,1,0,0,10,7,6,11,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236272 : Forces 13 101 12 [2,1,0,0,10,7,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154575 : Forces 13 101 11 [2,1,0,0,10,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236269⟩, step236270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236271⟩, True.intro⟩, step236272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236273 : Forces 13 101 12 [2,1,0,0,0,7,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236274 : Forces 13 101 12 [2,1,11,0,0,7,6,10,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step236275 : Forces 13 101 12 [2,1,0,11,0,7,6,10,8,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step236276 : Forces 13 101 12 [2,1,0,0,11,7,6,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236277 : Forces 13 101 12 [2,1,0,0,0,7,6,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step154576 : Forces 13 101 11 [2,1,0,0,0,7,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step236273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236274⟩, step236275⟩, step236276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154577 : Forces 13 101 11 [2,1,0,0,0,7,6,0,8,10,4,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step91214 : Forces 13 101 10 [2,1,0,0,0,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154573⟩, step154574⟩, step154575⟩, True.intro⟩, True.intro⟩, step154576⟩, True.intro⟩, step154577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44148 : Forces 13 101 9 [2,1,0,0,0,7,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91214
  decide +kernel

theorem step44149 : Forces 13 101 9 [2,1,0,0,0,7,6,0,0,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a2420e3491c318818c2),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step19676 : Forces 13 101 8 [2,1,0,0,0,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44144⟩, step44145⟩, step44146⟩, True.intro⟩, True.intro⟩, step44147⟩, step44148⟩, step44149⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
