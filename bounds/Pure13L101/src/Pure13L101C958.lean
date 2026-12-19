import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step129892 : Forces 13 101 11 [1,3,0,0,0,7,0,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step129893 : Forces 13 101 11 [1,3,10,0,0,7,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step204869 : Forces 13 101 12 [1,3,0,10,0,7,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204870 : Forces 13 101 12 [1,3,11,10,0,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295980 : Forces 13 101 13 [1,3,0,10,11,7,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373271 : Forces 13 101 14 [1,3,12,10,11,7,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373272 : Forces 13 101 14 [1,3,12,10,11,7,13,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step373273 : Forces 13 101 14 [1,3,12,10,11,7,0,9,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295981 : Forces 13 101 13 [1,3,12,10,11,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373272⟩, True.intro⟩, True.intro⟩, step373273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295982 : Forces 13 101 13 [1,3,0,10,11,7,12,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295983 : Forces 13 101 13 [1,3,0,10,11,7,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204871 : Forces 13 101 12 [1,3,0,10,11,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295982⟩, True.intro⟩, True.intro⟩, step295983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295984 : Forces 13 101 13 [1,3,0,10,0,7,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295985 : Forces 13 101 13 [1,3,12,10,0,7,11,9,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step373274 : Forces 13 101 14 [1,3,0,10,12,7,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373275 : Forces 13 101 14 [1,3,13,10,12,7,11,9,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step373276 : Forces 13 101 14 [1,3,0,10,12,7,11,9,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step295986 : Forces 13 101 13 [1,3,0,10,12,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295987 : Forces 13 101 13 [1,3,0,10,0,7,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204872 : Forces 13 101 12 [1,3,0,10,0,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295985⟩, True.intro⟩, step295986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204873 : Forces 13 101 12 [1,3,0,10,0,7,0,9,5,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129894 : Forces 13 101 11 [1,3,0,10,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204870⟩, True.intro⟩, step204871⟩, True.intro⟩, step204872⟩, True.intro⟩, True.intro⟩, step204873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204874 : Forces 13 101 12 [1,3,0,0,10,7,0,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204875 : Forces 13 101 12 [1,3,11,0,10,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295988 : Forces 13 101 13 [1,3,0,11,10,7,0,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step373277 : Forces 13 101 14 [1,3,12,11,10,7,0,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step373278 : Forces 13 101 14 [1,3,12,11,10,7,13,9,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step373279 : Forces 13 101 14 [1,3,12,11,10,7,0,9,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295989 : Forces 13 101 13 [1,3,12,11,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373278⟩, True.intro⟩, True.intro⟩, step373279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295990 : Forces 13 101 13 [1,3,0,11,10,7,12,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step295991 : Forces 13 101 13 [1,3,0,11,10,7,0,9,5,12,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204876 : Forces 13 101 12 [1,3,0,11,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295990⟩, True.intro⟩, True.intro⟩, step295991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295992 : Forces 13 101 13 [1,3,0,0,10,7,11,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373280 : Forces 13 101 14 [1,3,12,0,10,7,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step373281 : Forces 13 101 14 [1,3,12,13,10,7,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step373282 : Forces 13 101 14 [1,3,12,0,10,7,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step295993 : Forces 13 101 13 [1,3,12,0,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373283 : Forces 13 101 14 [1,3,0,12,10,7,11,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373284 : Forces 13 101 14 [1,3,13,12,10,7,11,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step373285 : Forces 13 101 14 [1,3,0,12,10,7,11,9,5,13,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step295994 : Forces 13 101 13 [1,3,0,12,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295995 : Forces 13 101 13 [1,3,0,0,10,7,11,9,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204877 : Forces 13 101 12 [1,3,0,0,10,7,11,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295993⟩, step295994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204878 : Forces 13 101 12 [1,3,0,0,10,7,0,9,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129895 : Forces 13 101 11 [1,3,0,0,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204875⟩, step204876⟩, True.intro⟩, True.intro⟩, step204877⟩, True.intro⟩, True.intro⟩, step204878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204879 : Forces 13 101 12 [1,3,0,0,0,7,10,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204880 : Forces 13 101 12 [1,3,11,0,0,7,10,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295996 : Forces 13 101 13 [1,3,0,11,0,7,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295997 : Forces 13 101 13 [1,3,12,11,0,7,10,9,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step295998 : Forces 13 101 13 [1,3,0,11,12,7,10,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step295999 : Forces 13 101 13 [1,3,0,11,0,7,10,9,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step204881 : Forces 13 101 12 [1,3,0,11,0,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step295996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295997⟩, True.intro⟩, step295998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296000 : Forces 13 101 13 [1,3,0,0,11,7,10,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373286 : Forces 13 101 14 [1,3,12,0,11,7,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step373287 : Forces 13 101 14 [1,3,12,13,11,7,10,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step373288 : Forces 13 101 14 [1,3,12,0,11,7,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step296001 : Forces 13 101 13 [1,3,12,0,11,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373289 : Forces 13 101 14 [1,3,0,12,11,7,10,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373290 : Forces 13 101 14 [1,3,13,12,11,7,10,9,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step373291 : Forces 13 101 14 [1,3,0,12,11,7,10,9,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step296002 : Forces 13 101 13 [1,3,0,12,11,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step373289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296003 : Forces 13 101 13 [1,3,0,0,11,7,10,9,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204882 : Forces 13 101 12 [1,3,0,0,11,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step296000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296001⟩, step296002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204883 : Forces 13 101 12 [1,3,0,0,0,7,10,9,5,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129896 : Forces 13 101 11 [1,3,0,0,0,7,10,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step204879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204880⟩, step204881⟩, step204882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129897 : Forces 13 101 11 [1,3,0,0,0,7,0,9,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71626 : Forces 13 101 10 [1,3,0,0,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step129892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129893⟩, step129894⟩, step129895⟩, True.intro⟩, step129896⟩, True.intro⟩, True.intro⟩, step129897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71627 : Forces 13 101 10 [1,3,0,0,0,7,0,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71628 : Forces 13 101 10 [1,3,0,0,0,0,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step129898 : Forces 13 101 11 [1,3,9,0,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step204884 : Forces 13 101 12 [1,3,9,10,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step204885 : Forces 13 101 12 [1,3,9,10,11,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step416220 : Forces 13 101 15 [1,3,9,10,0,11,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step437220 : Forces 13 101 16 [1,3,9,10,14,11,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437221 : Forces 13 101 16 [1,3,9,10,14,11,7,15,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step437222 : Forces 13 101 16 [1,3,9,10,14,11,7,0,5,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step416221 : Forces 13 101 15 [1,3,9,10,14,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437221⟩, True.intro⟩, step437222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416222 : Forces 13 101 15 [1,3,9,10,0,11,7,14,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step416223 : Forces 13 101 15 [1,3,9,10,0,11,7,0,5,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step373292 : Forces 13 101 14 [1,3,9,10,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416221⟩, True.intro⟩, True.intro⟩, step416222⟩, True.intro⟩, step416223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296004 : Forces 13 101 13 [1,3,9,10,0,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373292
  decide +kernel

theorem step204886 : Forces 13 101 12 [1,3,9,10,0,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296004
  decide +kernel

theorem step204887 : Forces 13 101 12 [1,3,9,10,0,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step204888 : Forces 13 101 12 [1,3,9,10,0,0,7,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step129899 : Forces 13 101 11 [1,3,9,10,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204885⟩, step204886⟩, True.intro⟩, step204887⟩, True.intro⟩, step204888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204889 : Forces 13 101 12 [1,3,9,0,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step416224 : Forces 13 101 15 [1,3,9,11,10,0,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step416225 : Forces 13 101 15 [1,3,9,11,10,14,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step416226 : Forces 13 101 15 [1,3,9,11,10,0,7,14,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416227 : Forces 13 101 15 [1,3,9,11,10,0,7,0,5,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step373293 : Forces 13 101 14 [1,3,9,11,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416225⟩, True.intro⟩, step416226⟩, True.intro⟩, step416227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296005 : Forces 13 101 13 [1,3,9,11,10,0,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373293
  decide +kernel

theorem step204890 : Forces 13 101 12 [1,3,9,11,10,0,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296005
  decide +kernel

theorem step416228 : Forces 13 101 15 [1,3,9,0,10,11,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437223 : Forces 13 101 16 [1,3,9,14,10,11,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437224 : Forces 13 101 16 [1,3,9,14,10,11,7,15,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step437225 : Forces 13 101 16 [1,3,9,14,10,11,7,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step416229 : Forces 13 101 15 [1,3,9,14,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437224⟩, True.intro⟩, step437225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416230 : Forces 13 101 15 [1,3,9,0,10,11,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437226 : Forces 13 101 16 [1,3,9,0,10,11,7,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437227 : Forces 13 101 16 [1,3,9,15,10,11,7,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437228 : Forces 13 101 16 [1,3,9,0,10,11,7,15,5,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step416231 : Forces 13 101 15 [1,3,9,0,10,11,7,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373294 : Forces 13 101 14 [1,3,9,0,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416230⟩, True.intro⟩, step416231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296006 : Forces 13 101 13 [1,3,9,0,10,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373294
  decide +kernel

theorem step204891 : Forces 13 101 12 [1,3,9,0,10,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296006
  decide +kernel

theorem step416232 : Forces 13 101 15 [1,3,9,0,10,0,7,11,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416233 : Forces 13 101 15 [1,3,9,14,10,0,7,11,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step437229 : Forces 13 101 16 [1,3,9,0,10,14,7,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437230 : Forces 13 101 16 [1,3,9,15,10,14,7,11,5,0,6,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step437231 : Forces 13 101 16 [1,3,9,0,10,14,7,11,5,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step416234 : Forces 13 101 15 [1,3,9,0,10,14,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437232 : Forces 13 101 16 [1,3,9,0,10,0,7,11,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437233 : Forces 13 101 16 [1,3,9,15,10,0,7,11,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437234 : Forces 13 101 16 [1,3,9,0,10,15,7,11,5,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step416235 : Forces 13 101 15 [1,3,9,0,10,0,7,11,5,14,6,2] [] Required := by
  refine splitGap ?_ step437232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437233⟩, True.intro⟩, step437234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373295 : Forces 13 101 14 [1,3,9,0,10,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step416232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416233⟩, True.intro⟩, step416234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296007 : Forces 13 101 13 [1,3,9,0,10,0,7,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373295
  decide +kernel

theorem step204892 : Forces 13 101 12 [1,3,9,0,10,0,7,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296007
  decide +kernel

theorem step204893 : Forces 13 101 12 [1,3,9,0,10,0,7,0,5,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step129900 : Forces 13 101 11 [1,3,9,0,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204890⟩, True.intro⟩, step204891⟩, True.intro⟩, step204892⟩, True.intro⟩, step204893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204894 : Forces 13 101 12 [1,3,9,0,0,10,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step416236 : Forces 13 101 15 [1,3,9,11,0,10,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step416237 : Forces 13 101 15 [1,3,9,11,14,10,7,0,5,0,6,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step437235 : Forces 13 101 16 [1,3,9,11,0,10,7,14,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437236 : Forces 13 101 16 [1,3,9,11,15,10,7,14,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step437237 : Forces 13 101 16 [1,3,9,11,0,10,7,14,5,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step416238 : Forces 13 101 15 [1,3,9,11,0,10,7,14,5,0,6,2] [] Required := by
  refine splitGap ?_ step437235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416239 : Forces 13 101 15 [1,3,9,11,0,10,7,0,5,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step373296 : Forces 13 101 14 [1,3,9,11,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416237⟩, True.intro⟩, True.intro⟩, step416238⟩, True.intro⟩, step416239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296008 : Forces 13 101 13 [1,3,9,11,0,10,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373296
  decide +kernel

theorem step204895 : Forces 13 101 12 [1,3,9,11,0,10,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296008
  decide +kernel

theorem step416240 : Forces 13 101 15 [1,3,9,0,11,10,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437238 : Forces 13 101 16 [1,3,9,14,11,10,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437239 : Forces 13 101 16 [1,3,9,14,11,10,7,15,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step437240 : Forces 13 101 16 [1,3,9,14,11,10,7,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step416241 : Forces 13 101 15 [1,3,9,14,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437239⟩, True.intro⟩, step437240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416242 : Forces 13 101 15 [1,3,9,0,11,10,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437241 : Forces 13 101 16 [1,3,9,0,11,10,7,0,5,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step437242 : Forces 13 101 16 [1,3,9,15,11,10,7,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437243 : Forces 13 101 16 [1,3,9,0,11,10,7,15,5,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step416243 : Forces 13 101 15 [1,3,9,0,11,10,7,0,5,14,6,2] [] Required := by
  refine splitGap ?_ step437241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373297 : Forces 13 101 14 [1,3,9,0,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step416240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416242⟩, True.intro⟩, step416243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296009 : Forces 13 101 13 [1,3,9,0,11,10,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step373297
  decide +kernel

theorem step204896 : Forces 13 101 12 [1,3,9,0,11,10,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step296009
  decide +kernel

theorem step204897 : Forces 13 101 12 [1,3,9,0,0,10,7,11,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step204898 : Forces 13 101 12 [1,3,9,0,0,10,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129901 : Forces 13 101 11 [1,3,9,0,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204895⟩, step204896⟩, True.intro⟩, True.intro⟩, step204897⟩, True.intro⟩, step204898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129902 : Forces 13 101 11 [1,3,9,0,0,0,7,10,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step129903 : Forces 13 101 11 [1,3,9,0,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step71629 : Forces 13 101 10 [1,3,9,0,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129899⟩, step129900⟩, step129901⟩, True.intro⟩, step129902⟩, True.intro⟩, step129903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129904 : Forces 13 101 11 [1,3,0,9,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204899 : Forces 13 101 12 [1,3,10,9,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step296010 : Forces 13 101 13 [1,3,10,9,11,0,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step296011 : Forces 13 101 13 [1,3,10,9,11,12,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step296012 : Forces 13 101 13 [1,3,10,9,11,0,7,12,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step296013 : Forces 13 101 13 [1,3,10,9,11,0,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204900 : Forces 13 101 12 [1,3,10,9,11,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296011⟩, True.intro⟩, step296012⟩, True.intro⟩, step296013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296014 : Forces 13 101 13 [1,3,10,9,0,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step296015 : Forces 13 101 13 [1,3,10,9,12,11,7,0,5,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step296016 : Forces 13 101 13 [1,3,10,9,0,11,7,12,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step296017 : Forces 13 101 13 [1,3,10,9,0,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204901 : Forces 13 101 12 [1,3,10,9,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296015⟩, True.intro⟩, True.intro⟩, step296016⟩, True.intro⟩, step296017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204902 : Forces 13 101 12 [1,3,10,9,0,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step204903 : Forces 13 101 12 [1,3,10,9,0,0,7,0,5,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step129905 : Forces 13 101 11 [1,3,10,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204900⟩, step204901⟩, True.intro⟩, step204902⟩, True.intro⟩, step204903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204904 : Forces 13 101 12 [1,3,0,9,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296018 : Forces 13 101 13 [1,3,11,9,10,0,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step296019 : Forces 13 101 13 [1,3,11,9,10,12,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296020 : Forces 13 101 13 [1,3,11,9,10,0,7,12,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step296021 : Forces 13 101 13 [1,3,11,9,10,0,7,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step204905 : Forces 13 101 12 [1,3,11,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296019⟩, True.intro⟩, step296020⟩, True.intro⟩, step296021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296022 : Forces 13 101 13 [1,3,0,9,10,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step296023 : Forces 13 101 13 [1,3,12,9,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step296024 : Forces 13 101 13 [1,3,0,9,10,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296025 : Forces 13 101 13 [1,3,0,9,10,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204906 : Forces 13 101 12 [1,3,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296024⟩, True.intro⟩, step296025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296026 : Forces 13 101 13 [1,3,0,9,10,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step296027 : Forces 13 101 13 [1,3,12,9,10,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step296028 : Forces 13 101 13 [1,3,0,9,10,12,7,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296029 : Forces 13 101 13 [1,3,0,9,10,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204907 : Forces 13 101 12 [1,3,0,9,10,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step296026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296027⟩, True.intro⟩, True.intro⟩, step296028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204908 : Forces 13 101 12 [1,3,0,9,10,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129906 : Forces 13 101 11 [1,3,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204905⟩, True.intro⟩, True.intro⟩, step204906⟩, True.intro⟩, step204907⟩, True.intro⟩, step204908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204909 : Forces 13 101 12 [1,3,0,9,0,10,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step296030 : Forces 13 101 13 [1,3,11,9,0,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step373298 : Forces 13 101 14 [1,3,11,9,12,10,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373299 : Forces 13 101 14 [1,3,11,9,12,10,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step373300 : Forces 13 101 14 [1,3,11,9,12,10,7,0,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296031 : Forces 13 101 13 [1,3,11,9,12,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373299⟩, True.intro⟩, step373300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296032 : Forces 13 101 13 [1,3,11,9,0,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step296033 : Forces 13 101 13 [1,3,11,9,0,10,7,0,5,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step204910 : Forces 13 101 12 [1,3,11,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296031⟩, True.intro⟩, True.intro⟩, step296032⟩, True.intro⟩, step296033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296034 : Forces 13 101 13 [1,3,0,9,11,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step296035 : Forces 13 101 13 [1,3,12,9,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step296036 : Forces 13 101 13 [1,3,0,9,11,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step296037 : Forces 13 101 13 [1,3,0,9,11,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204911 : Forces 13 101 12 [1,3,0,9,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296036⟩, True.intro⟩, step296037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296038 : Forces 13 101 13 [1,3,0,9,0,10,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step296039 : Forces 13 101 13 [1,3,12,9,0,10,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step373301 : Forces 13 101 14 [1,3,0,9,12,10,7,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373302 : Forces 13 101 14 [1,3,13,9,12,10,7,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step373303 : Forces 13 101 14 [1,3,0,9,12,10,7,11,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296040 : Forces 13 101 13 [1,3,0,9,12,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step373301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296041 : Forces 13 101 13 [1,3,0,9,0,10,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204912 : Forces 13 101 12 [1,3,0,9,0,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step296038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296039⟩, True.intro⟩, step296040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204913 : Forces 13 101 12 [1,3,0,9,0,10,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129907 : Forces 13 101 11 [1,3,0,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204910⟩, True.intro⟩, step204911⟩, True.intro⟩, True.intro⟩, step204912⟩, True.intro⟩, step204913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204914 : Forces 13 101 12 [1,3,0,9,0,0,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204915 : Forces 13 101 12 [1,3,11,9,0,0,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step296042 : Forces 13 101 13 [1,3,0,9,11,0,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step296043 : Forces 13 101 13 [1,3,12,9,11,0,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373304 : Forces 13 101 14 [1,3,0,9,11,12,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373305 : Forces 13 101 14 [1,3,13,9,11,12,7,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step373306 : Forces 13 101 14 [1,3,0,9,11,12,7,10,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step296044 : Forces 13 101 13 [1,3,0,9,11,12,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296045 : Forces 13 101 13 [1,3,0,9,11,0,7,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204916 : Forces 13 101 12 [1,3,0,9,11,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296043⟩, True.intro⟩, True.intro⟩, step296044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296046 : Forces 13 101 13 [1,3,0,9,0,11,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step296047 : Forces 13 101 13 [1,3,12,9,0,11,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373307 : Forces 13 101 14 [1,3,0,9,12,11,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373308 : Forces 13 101 14 [1,3,13,9,12,11,7,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step373309 : Forces 13 101 14 [1,3,0,9,12,11,7,10,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296048 : Forces 13 101 13 [1,3,0,9,12,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296049 : Forces 13 101 13 [1,3,0,9,0,11,7,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204917 : Forces 13 101 12 [1,3,0,9,0,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296047⟩, True.intro⟩, step296048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204918 : Forces 13 101 12 [1,3,0,9,0,0,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129908 : Forces 13 101 11 [1,3,0,9,0,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204915⟩, True.intro⟩, step204916⟩, step204917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204919 : Forces 13 101 12 [1,3,0,9,0,0,7,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204920 : Forces 13 101 12 [1,3,11,9,0,0,7,0,5,10,6,2] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step296050 : Forces 13 101 13 [1,3,0,9,11,0,7,0,5,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296051 : Forces 13 101 13 [1,3,12,9,11,0,7,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step296052 : Forces 13 101 13 [1,3,0,9,11,12,7,0,5,10,6,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step296053 : Forces 13 101 13 [1,3,0,9,11,0,7,12,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step204921 : Forces 13 101 12 [1,3,0,9,11,0,7,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step296050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296051⟩, True.intro⟩, True.intro⟩, step296052⟩, True.intro⟩, step296053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204922 : Forces 13 101 12 [1,3,0,9,0,11,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step204923 : Forces 13 101 12 [1,3,0,9,0,0,7,11,5,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step129909 : Forces 13 101 11 [1,3,0,9,0,0,7,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204920⟩, True.intro⟩, step204921⟩, step204922⟩, True.intro⟩, step204923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71630 : Forces 13 101 10 [1,3,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129905⟩, True.intro⟩, step129906⟩, step129907⟩, True.intro⟩, step129908⟩, True.intro⟩, step129909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129910 : Forces 13 101 11 [1,3,0,0,9,0,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204924 : Forces 13 101 12 [1,3,10,0,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step296054 : Forces 13 101 13 [1,3,10,11,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step296055 : Forces 13 101 13 [1,3,10,11,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step296056 : Forces 13 101 13 [1,3,10,11,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step296057 : Forces 13 101 13 [1,3,10,11,9,0,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204925 : Forces 13 101 12 [1,3,10,11,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296055⟩, True.intro⟩, step296056⟩, True.intro⟩, step296057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296058 : Forces 13 101 13 [1,3,10,0,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437244 : Forces 13 101 16 [1,3,10,12,9,11,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437245 : Forces 13 101 16 [1,3,10,12,9,11,7,15,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step437246 : Forces 13 101 16 [1,3,10,12,9,11,7,0,5,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step416244 : Forces 13 101 15 [1,3,10,12,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step437244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437245⟩, True.intro⟩, step437246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373310 : Forces 13 101 14 [1,3,10,12,9,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416244
  decide +kernel

theorem step296059 : Forces 13 101 13 [1,3,10,12,9,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373310
  decide +kernel

theorem step437247 : Forces 13 101 16 [1,3,10,0,9,11,7,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437248 : Forces 13 101 16 [1,3,10,15,9,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step437249 : Forces 13 101 16 [1,3,10,0,9,11,7,12,5,15,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step416245 : Forces 13 101 15 [1,3,10,0,9,11,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step437247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373311 : Forces 13 101 14 [1,3,10,0,9,11,7,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416245
  decide +kernel

theorem step296060 : Forces 13 101 13 [1,3,10,0,9,11,7,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373311
  decide +kernel

theorem step296061 : Forces 13 101 13 [1,3,10,0,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204926 : Forces 13 101 12 [1,3,10,0,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296060⟩, True.intro⟩, step296061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296062 : Forces 13 101 13 [1,3,10,0,9,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437250 : Forces 13 101 16 [1,3,10,12,9,0,7,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437251 : Forces 13 101 16 [1,3,10,12,9,15,7,11,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step437252 : Forces 13 101 16 [1,3,10,12,9,0,7,11,5,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step416246 : Forces 13 101 15 [1,3,10,12,9,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373312 : Forces 13 101 14 [1,3,10,12,9,0,7,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416246
  decide +kernel

theorem step296063 : Forces 13 101 13 [1,3,10,12,9,0,7,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373312
  decide +kernel

theorem step437253 : Forces 13 101 16 [1,3,10,0,9,12,7,11,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437254 : Forces 13 101 16 [1,3,10,15,9,12,7,11,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step437255 : Forces 13 101 16 [1,3,10,0,9,12,7,11,5,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step416247 : Forces 13 101 15 [1,3,10,0,9,12,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step437253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373313 : Forces 13 101 14 [1,3,10,0,9,12,7,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step416247
  decide +kernel

theorem step296064 : Forces 13 101 13 [1,3,10,0,9,12,7,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step373313
  decide +kernel

theorem step296065 : Forces 13 101 13 [1,3,10,0,9,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204927 : Forces 13 101 12 [1,3,10,0,9,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step296062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296063⟩, True.intro⟩, step296064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204928 : Forces 13 101 12 [1,3,10,0,9,0,7,0,5,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step129911 : Forces 13 101 11 [1,3,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204925⟩, True.intro⟩, step204926⟩, True.intro⟩, step204927⟩, True.intro⟩, step204928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204929 : Forces 13 101 12 [1,3,0,10,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296066 : Forces 13 101 13 [1,3,11,10,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step296067 : Forces 13 101 13 [1,3,11,10,9,12,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296068 : Forces 13 101 13 [1,3,11,10,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step296069 : Forces 13 101 13 [1,3,11,10,9,0,7,0,5,12,6,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step204930 : Forces 13 101 12 [1,3,11,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296067⟩, True.intro⟩, step296068⟩, True.intro⟩, step296069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296070 : Forces 13 101 13 [1,3,0,10,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step373314 : Forces 13 101 14 [1,3,12,10,9,11,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step373315 : Forces 13 101 14 [1,3,12,10,9,11,7,13,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step373316 : Forces 13 101 14 [1,3,12,10,9,11,7,0,5,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step296071 : Forces 13 101 13 [1,3,12,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step373314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373315⟩, True.intro⟩, step373316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296072 : Forces 13 101 13 [1,3,0,10,9,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step296073 : Forces 13 101 13 [1,3,0,10,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204931 : Forces 13 101 12 [1,3,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296072⟩, True.intro⟩, step296073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296074 : Forces 13 101 13 [1,3,0,10,9,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step296075 : Forces 13 101 13 [1,3,12,10,9,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step296076 : Forces 13 101 13 [1,3,0,10,9,12,7,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296077 : Forces 13 101 13 [1,3,0,10,9,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204932 : Forces 13 101 12 [1,3,0,10,9,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step296074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296075⟩, True.intro⟩, True.intro⟩, step296076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204933 : Forces 13 101 12 [1,3,0,10,9,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step129912 : Forces 13 101 11 [1,3,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204930⟩, True.intro⟩, True.intro⟩, step204931⟩, True.intro⟩, step204932⟩, True.intro⟩, step204933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204934 : Forces 13 101 12 [1,3,0,0,9,10,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step296078 : Forces 13 101 13 [1,3,11,0,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step296079 : Forces 13 101 13 [1,3,11,12,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step296080 : Forces 13 101 13 [1,3,11,0,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step296081 : Forces 13 101 13 [1,3,11,0,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step204935 : Forces 13 101 12 [1,3,11,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296080⟩, True.intro⟩, step296081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296082 : Forces 13 101 13 [1,3,0,11,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step296083 : Forces 13 101 13 [1,3,12,11,9,10,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step296084 : Forces 13 101 13 [1,3,0,11,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step296085 : Forces 13 101 13 [1,3,0,11,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204936 : Forces 13 101 12 [1,3,0,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step296082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296084⟩, True.intro⟩, step296085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296086 : Forces 13 101 13 [1,3,0,0,9,10,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step296087 : Forces 13 101 13 [1,3,12,0,9,10,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step373317 : Forces 13 101 14 [1,3,0,12,9,10,7,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373318 : Forces 13 101 14 [1,3,13,12,9,10,7,11,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step373319 : Forces 13 101 14 [1,3,0,12,9,10,7,11,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296088 : Forces 13 101 13 [1,3,0,12,9,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step373317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296089 : Forces 13 101 13 [1,3,0,0,9,10,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204937 : Forces 13 101 12 [1,3,0,0,9,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step296086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296087⟩, step296088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204938 : Forces 13 101 12 [1,3,0,0,9,10,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step129913 : Forces 13 101 11 [1,3,0,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step204934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204935⟩, step204936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204937⟩, True.intro⟩, step204938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204939 : Forces 13 101 12 [1,3,0,0,9,0,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204940 : Forces 13 101 12 [1,3,11,0,9,0,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step296090 : Forces 13 101 13 [1,3,0,11,9,0,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step296091 : Forces 13 101 13 [1,3,12,11,9,0,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373320 : Forces 13 101 14 [1,3,0,11,9,12,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373321 : Forces 13 101 14 [1,3,13,11,9,12,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373322 : Forces 13 101 14 [1,3,0,11,9,12,7,10,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step296092 : Forces 13 101 13 [1,3,0,11,9,12,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296093 : Forces 13 101 13 [1,3,0,11,9,0,7,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step204941 : Forces 13 101 12 [1,3,0,11,9,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296091⟩, True.intro⟩, True.intro⟩, step296092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296094 : Forces 13 101 13 [1,3,0,0,9,11,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step296095 : Forces 13 101 13 [1,3,12,0,9,11,7,10,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step373323 : Forces 13 101 14 [1,3,0,12,9,11,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step373324 : Forces 13 101 14 [1,3,13,12,9,11,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step373325 : Forces 13 101 14 [1,3,0,12,9,11,7,10,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step296096 : Forces 13 101 13 [1,3,0,12,9,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step373323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296097 : Forces 13 101 13 [1,3,0,0,9,11,7,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step204942 : Forces 13 101 12 [1,3,0,0,9,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step296094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296095⟩, step296096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204943 : Forces 13 101 12 [1,3,0,0,9,0,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129914 : Forces 13 101 11 [1,3,0,0,9,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step204939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204940⟩, step204941⟩, True.intro⟩, step204942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204944 : Forces 13 101 12 [1,3,0,0,9,0,7,0,5,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204945 : Forces 13 101 12 [1,3,11,0,9,0,7,0,5,10,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step296098 : Forces 13 101 13 [1,3,0,11,9,0,7,0,5,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296099 : Forces 13 101 13 [1,3,12,11,9,0,7,0,5,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step296100 : Forces 13 101 13 [1,3,0,11,9,12,7,0,5,10,6,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step296101 : Forces 13 101 13 [1,3,0,11,9,0,7,12,5,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step204946 : Forces 13 101 12 [1,3,0,11,9,0,7,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step296098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296099⟩, True.intro⟩, True.intro⟩, step296100⟩, True.intro⟩, step296101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204947 : Forces 13 101 12 [1,3,0,0,9,11,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step204948 : Forces 13 101 12 [1,3,0,0,9,0,7,11,5,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step129915 : Forces 13 101 11 [1,3,0,0,9,0,7,0,5,10,6,2] [] Required := by
  refine splitGap ?_ step204944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204945⟩, step204946⟩, True.intro⟩, step204947⟩, True.intro⟩, step204948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71631 : Forces 13 101 10 [1,3,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step129910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129911⟩, step129912⟩, True.intro⟩, step129913⟩, True.intro⟩, step129914⟩, True.intro⟩, step129915⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
