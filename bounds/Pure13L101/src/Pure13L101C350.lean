import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step110772 : Forces 13 101 11 [1,5,0,0,0,2,0,9,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177950 : Forces 13 101 12 [1,5,10,0,0,2,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265970 : Forces 13 101 13 [1,5,10,11,0,2,0,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265971 : Forces 13 101 13 [1,5,10,11,12,2,0,9,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265972 : Forces 13 101 13 [1,5,10,11,0,2,12,9,8,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step265973 : Forces 13 101 13 [1,5,10,11,0,2,0,9,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177951 : Forces 13 101 12 [1,5,10,11,0,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step265970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265971⟩, True.intro⟩, step265972⟩, True.intro⟩, True.intro⟩, step265973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265974 : Forces 13 101 13 [1,5,10,0,11,2,0,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265975 : Forces 13 101 13 [1,5,10,12,11,2,0,9,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265976 : Forces 13 101 13 [1,5,10,0,11,2,12,9,8,0,4,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step265977 : Forces 13 101 13 [1,5,10,0,11,2,0,9,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177952 : Forces 13 101 12 [1,5,10,0,11,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step265974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265975⟩, True.intro⟩, True.intro⟩, step265976⟩, True.intro⟩, True.intro⟩, step265977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265978 : Forces 13 101 13 [1,5,10,0,0,2,11,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step265979 : Forces 13 101 13 [1,5,10,12,0,2,11,9,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step265980 : Forces 13 101 13 [1,5,10,0,12,2,11,9,8,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step265981 : Forces 13 101 13 [1,5,10,0,0,2,11,9,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177953 : Forces 13 101 12 [1,5,10,0,0,2,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step265978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265979⟩, step265980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177954 : Forces 13 101 12 [1,5,10,0,0,2,0,9,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step110773 : Forces 13 101 11 [1,5,10,0,0,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step177950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177951⟩, step177952⟩, True.intro⟩, step177953⟩, True.intro⟩, True.intro⟩, step177954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177955 : Forces 13 101 12 [1,5,0,10,0,2,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177956 : Forces 13 101 12 [1,5,11,10,0,2,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step265982 : Forces 13 101 13 [1,5,0,10,11,2,0,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265983 : Forces 13 101 13 [1,5,12,10,11,2,0,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step265984 : Forces 13 101 13 [1,5,0,10,11,2,12,9,8,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step407235 : Forces 13 101 15 [1,5,0,10,11,2,0,9,8,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step407236 : Forces 13 101 15 [1,5,14,10,11,2,0,9,8,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407237 : Forces 13 101 15 [1,5,0,10,11,2,14,9,8,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step355745 : Forces 13 101 14 [1,5,0,10,11,2,0,9,8,12,4,3] [] Required := by
  refine splitGap ?_ step407235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265985 : Forces 13 101 13 [1,5,0,10,11,2,0,9,8,12,4,3] [] Required := by
  refine advance 4 6 ?_ step355745
  decide +kernel

theorem step177957 : Forces 13 101 12 [1,5,0,10,11,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step265982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265984⟩, True.intro⟩, True.intro⟩, step265985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265986 : Forces 13 101 13 [1,5,0,10,0,2,11,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265987 : Forces 13 101 13 [1,5,12,10,0,2,11,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step265988 : Forces 13 101 13 [1,5,0,10,12,2,11,9,8,0,4,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step265989 : Forces 13 101 13 [1,5,0,10,0,2,11,9,8,12,4,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step177958 : Forces 13 101 12 [1,5,0,10,0,2,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step265986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265987⟩, True.intro⟩, step265988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265990 : Forces 13 101 13 [1,5,0,10,0,2,0,9,8,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265991 : Forces 13 101 13 [1,5,12,10,0,2,0,9,8,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step355746 : Forces 13 101 14 [1,5,0,10,12,2,0,9,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step355747 : Forces 13 101 14 [1,5,13,10,12,2,0,9,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355748 : Forces 13 101 14 [1,5,0,10,12,2,13,9,8,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265992 : Forces 13 101 13 [1,5,0,10,12,2,0,9,8,11,4,3] [] Required := by
  refine splitGap ?_ step355746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265993 : Forces 13 101 13 [1,5,0,10,0,2,12,9,8,11,4,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step177959 : Forces 13 101 12 [1,5,0,10,0,2,0,9,8,11,4,3] [] Required := by
  refine splitGap ?_ step265990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265991⟩, True.intro⟩, step265992⟩, True.intro⟩, step265993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110774 : Forces 13 101 11 [1,5,0,10,0,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step177955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177956⟩, True.intro⟩, step177957⟩, True.intro⟩, step177958⟩, True.intro⟩, True.intro⟩, step177959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177960 : Forces 13 101 12 [1,5,0,0,10,2,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step177961 : Forces 13 101 12 [1,5,11,0,10,2,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355749 : Forces 13 101 14 [1,5,0,11,10,2,0,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355750 : Forces 13 101 14 [1,5,13,11,10,2,0,9,8,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step407238 : Forces 13 101 15 [1,5,0,11,10,2,13,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407239 : Forces 13 101 15 [1,5,14,11,10,2,13,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step407240 : Forces 13 101 15 [1,5,0,11,10,2,13,9,8,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step355751 : Forces 13 101 14 [1,5,0,11,10,2,13,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step407238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355752 : Forces 13 101 14 [1,5,0,11,10,2,0,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step265994 : Forces 13 101 13 [1,5,0,11,10,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step355749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355751⟩, True.intro⟩, True.intro⟩, step355752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177962 : Forces 13 101 12 [1,5,0,11,10,2,0,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265994
  decide +kernel

theorem step407241 : Forces 13 101 15 [1,5,0,0,10,2,11,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step407242 : Forces 13 101 15 [1,5,14,0,10,2,11,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step433544 : Forces 13 101 16 [1,5,0,14,10,2,11,9,8,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433545 : Forces 13 101 16 [1,5,15,14,10,2,11,9,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step433546 : Forces 13 101 16 [1,5,0,14,10,2,11,9,8,15,4,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407243 : Forces 13 101 15 [1,5,0,14,10,2,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step433544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407244 : Forces 13 101 15 [1,5,0,0,10,2,11,9,8,14,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step355753 : Forces 13 101 14 [1,5,0,0,10,2,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step407241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407242⟩, step407243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265995 : Forces 13 101 13 [1,5,0,0,10,2,11,9,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355753
  decide +kernel

theorem step177963 : Forces 13 101 12 [1,5,0,0,10,2,11,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step265995
  decide +kernel

theorem step355754 : Forces 13 101 14 [1,5,0,0,10,2,0,9,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355755 : Forces 13 101 14 [1,5,13,0,10,2,0,9,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355756 : Forces 13 101 14 [1,5,0,13,10,2,0,9,8,11,4,3] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step355757 : Forces 13 101 14 [1,5,0,0,10,2,13,9,8,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265996 : Forces 13 101 13 [1,5,0,0,10,2,0,9,8,11,4,3] [] Required := by
  refine splitGap ?_ step355754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355755⟩, step355756⟩, True.intro⟩, True.intro⟩, step355757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177964 : Forces 13 101 12 [1,5,0,0,10,2,0,9,8,11,4,3] [] Required := by
  refine advance 4 6 ?_ step265996
  decide +kernel

theorem step110775 : Forces 13 101 11 [1,5,0,0,10,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step177960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177961⟩, step177962⟩, True.intro⟩, True.intro⟩, step177963⟩, True.intro⟩, True.intro⟩, step177964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177965 : Forces 13 101 12 [1,5,0,0,0,2,10,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step177966 : Forces 13 101 12 [1,5,11,0,0,2,10,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355758 : Forces 13 101 14 [1,5,0,11,0,2,10,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step355759 : Forces 13 101 14 [1,5,13,11,0,2,10,9,8,0,4,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step407245 : Forces 13 101 15 [1,5,0,11,13,2,10,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407246 : Forces 13 101 15 [1,5,14,11,13,2,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step407247 : Forces 13 101 15 [1,5,0,11,13,2,10,9,8,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355760 : Forces 13 101 14 [1,5,0,11,13,2,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step407245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355761 : Forces 13 101 14 [1,5,0,11,0,2,10,9,8,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step265997 : Forces 13 101 13 [1,5,0,11,0,2,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step355758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355759⟩, True.intro⟩, step355760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177967 : Forces 13 101 12 [1,5,0,11,0,2,10,9,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265997
  decide +kernel

theorem step407248 : Forces 13 101 15 [1,5,0,0,11,2,10,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step407249 : Forces 13 101 15 [1,5,14,0,11,2,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step407250 : Forces 13 101 15 [1,5,0,14,11,2,10,9,8,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407251 : Forces 13 101 15 [1,5,0,0,11,2,10,9,8,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step355762 : Forces 13 101 14 [1,5,0,0,11,2,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step407248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407249⟩, step407250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265998 : Forces 13 101 13 [1,5,0,0,11,2,10,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step355762
  decide +kernel

theorem step177968 : Forces 13 101 12 [1,5,0,0,11,2,10,9,8,0,4,3] [] Required := by
  refine advance 5 7 ?_ step265998
  decide +kernel

theorem step177969 : Forces 13 101 12 [1,5,0,0,0,2,10,9,8,11,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step110776 : Forces 13 101 11 [1,5,0,0,0,2,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step177965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177966⟩, step177967⟩, step177968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110777 : Forces 13 101 11 [1,5,0,0,0,2,0,9,8,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step58398 : Forces 13 101 10 [1,5,0,0,0,2,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step110772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110773⟩, step110774⟩, step110775⟩, True.intro⟩, step110776⟩, True.intro⟩, True.intro⟩, step110777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58399 : Forces 13 101 10 [1,5,0,0,0,2,0,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0xaa241cc3cd24418820c2),(1,p 0xaa241cc3cd24318818c2)] ?_
  decide +kernel

theorem step58400 : Forces 13 101 10 [1,5,0,0,0,2,0,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58401 : Forces 13 101 10 [1,5,9,0,0,2,0,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step110778 : Forces 13 101 11 [1,5,0,9,0,2,0,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110779 : Forces 13 101 11 [1,5,10,9,0,2,0,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step110780 : Forces 13 101 11 [1,5,0,9,10,2,0,0,0,8,4,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step110781 : Forces 13 101 11 [1,5,0,9,0,2,10,0,0,8,4,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step177970 : Forces 13 101 12 [1,5,0,9,0,2,0,10,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177971 : Forces 13 101 12 [1,5,11,9,0,2,0,10,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step407252 : Forces 13 101 15 [1,5,0,9,11,2,0,10,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step407253 : Forces 13 101 15 [1,5,14,9,11,2,0,10,0,8,4,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step407254 : Forces 13 101 15 [1,5,0,9,11,2,14,10,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step407255 : Forces 13 101 15 [1,5,0,9,11,2,0,10,14,8,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step355763 : Forces 13 101 14 [1,5,0,9,11,2,0,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step407252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407254⟩, True.intro⟩, step407255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265999 : Forces 13 101 13 [1,5,0,9,11,2,0,10,0,8,4,3] [] Required := by
  refine advance 4 6 ?_ step355763
  decide +kernel

theorem step177972 : Forces 13 101 12 [1,5,0,9,11,2,0,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step265999
  decide +kernel

theorem step407256 : Forces 13 101 15 [1,5,0,9,0,2,11,10,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407257 : Forces 13 101 15 [1,5,14,9,0,2,11,10,0,8,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step407258 : Forces 13 101 15 [1,5,0,9,14,2,11,10,0,8,4,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step444962 : Forces 13 101 17 [1,5,0,9,0,2,11,10,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step444963 : Forces 13 101 17 [1,5,16,9,0,2,11,10,14,8,4,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step444964 : Forces 13 101 17 [1,5,0,9,16,2,11,10,14,8,4,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step433547 : Forces 13 101 16 [1,5,0,9,0,2,11,10,14,8,4,3] [] Required := by
  refine splitGap ?_ step444962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444963⟩, True.intro⟩, step444964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407259 : Forces 13 101 15 [1,5,0,9,0,2,11,10,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433547
  decide +kernel

theorem step355764 : Forces 13 101 14 [1,5,0,9,0,2,11,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step407256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407257⟩, True.intro⟩, step407258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266000 : Forces 13 101 13 [1,5,0,9,0,2,11,10,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step355764
  decide +kernel

theorem step177973 : Forces 13 101 12 [1,5,0,9,0,2,11,10,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step266000
  decide +kernel

theorem step177974 : Forces 13 101 12 [1,5,0,9,0,2,0,10,11,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110782 : Forces 13 101 11 [1,5,0,9,0,2,0,10,0,8,4,3] [] Required := by
  refine splitGap ?_ step177970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177971⟩, True.intro⟩, step177972⟩, True.intro⟩, step177973⟩, True.intro⟩, step177974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110783 : Forces 13 101 11 [1,5,0,9,0,2,0,0,10,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x5d120e61e314824418820c2),(1,p 0x4d120e61e314824318818c2)] ?_
  decide +kernel

theorem step58402 : Forces 13 101 10 [1,5,0,9,0,2,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step110778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110779⟩, True.intro⟩, step110780⟩, True.intro⟩, step110781⟩, step110782⟩, step110783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58403 : Forces 13 101 10 [1,5,0,0,9,2,0,0,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step58404 : Forces 13 101 10 [1,5,0,0,0,2,9,0,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step110784 : Forces 13 101 11 [1,5,0,0,0,2,0,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110785 : Forces 13 101 11 [1,5,10,0,0,2,0,9,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step177975 : Forces 13 101 12 [1,5,0,10,0,2,0,9,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177976 : Forces 13 101 12 [1,5,11,10,0,2,0,9,0,8,4,3] [] Required := by
  refine priced 10001 [(1667,p 0xc92941120e61a3148),(833,p 0x4a52447398314a),(833,p 0x12948739c314a)] ?_
  decide +kernel

theorem step407260 : Forces 13 101 15 [1,5,0,10,11,2,0,9,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step444965 : Forces 13 101 17 [1,5,14,10,11,2,0,9,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444966 : Forces 13 101 17 [1,5,14,10,11,2,16,9,0,8,4,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step444967 : Forces 13 101 17 [1,5,14,10,11,2,0,9,16,8,4,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step433548 : Forces 13 101 16 [1,5,14,10,11,2,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step444965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444966⟩, True.intro⟩, step444967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407261 : Forces 13 101 15 [1,5,14,10,11,2,0,9,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433548
  decide +kernel

theorem step407262 : Forces 13 101 15 [1,5,0,10,11,2,14,9,0,8,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step407263 : Forces 13 101 15 [1,5,0,10,11,2,0,9,14,8,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step355765 : Forces 13 101 14 [1,5,0,10,11,2,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step407260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407262⟩, True.intro⟩, step407263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266001 : Forces 13 101 13 [1,5,0,10,11,2,0,9,0,8,4,3] [] Required := by
  refine advance 4 6 ?_ step355765
  decide +kernel

theorem step177977 : Forces 13 101 12 [1,5,0,10,11,2,0,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step266001
  decide +kernel

theorem step407264 : Forces 13 101 15 [1,5,0,10,0,2,11,9,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407265 : Forces 13 101 15 [1,5,14,10,0,2,11,9,0,8,4,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step407266 : Forces 13 101 15 [1,5,0,10,14,2,11,9,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step407267 : Forces 13 101 15 [1,5,0,10,0,2,11,9,14,8,4,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step355766 : Forces 13 101 14 [1,5,0,10,0,2,11,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step407264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407265⟩, True.intro⟩, step407266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266002 : Forces 13 101 13 [1,5,0,10,0,2,11,9,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step355766
  decide +kernel

theorem step177978 : Forces 13 101 12 [1,5,0,10,0,2,11,9,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step266002
  decide +kernel

theorem step177979 : Forces 13 101 12 [1,5,0,10,0,2,0,9,11,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110786 : Forces 13 101 11 [1,5,0,10,0,2,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step177975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177976⟩, True.intro⟩, step177977⟩, True.intro⟩, step177978⟩, True.intro⟩, step177979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110787 : Forces 13 101 11 [1,5,0,0,10,2,0,9,0,8,4,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step110788 : Forces 13 101 11 [1,5,0,0,0,2,10,9,0,8,4,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step110789 : Forces 13 101 11 [1,5,0,0,0,2,0,9,10,8,4,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step58405 : Forces 13 101 10 [1,5,0,0,0,2,0,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step110784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110785⟩, step110786⟩, step110787⟩, True.intro⟩, step110788⟩, True.intro⟩, step110789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58406 : Forces 13 101 10 [1,5,0,0,0,2,0,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0xaa241cc3cd24418820c2),(1,p 0xaa241cc3cd24318818c2)] ?_
  decide +kernel

theorem step26833 : Forces 13 101 9 [1,5,0,0,0,2,0,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step58400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58401⟩, step58402⟩, step58403⟩, True.intro⟩, step58404⟩, step58405⟩, step58406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
