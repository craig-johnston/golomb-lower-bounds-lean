import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42865 : Forces 13 101 9 [1,0,0,6,0,0,4,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step151601 : Forces 13 101 11 [1,8,0,6,0,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231525 : Forces 13 101 12 [1,8,10,6,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325956 : Forces 13 101 13 [1,8,10,6,11,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325957 : Forces 13 101 13 [1,8,10,6,11,12,4,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step325958 : Forces 13 101 13 [1,8,10,6,11,0,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325959 : Forces 13 101 13 [1,8,10,6,11,0,4,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231526 : Forces 13 101 12 [1,8,10,6,11,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325957⟩, True.intro⟩, step325958⟩, True.intro⟩, step325959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325960 : Forces 13 101 13 [1,8,10,6,0,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325961 : Forces 13 101 13 [1,8,10,6,12,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325962 : Forces 13 101 13 [1,8,10,6,0,11,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325963 : Forces 13 101 13 [1,8,10,6,0,11,4,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231527 : Forces 13 101 12 [1,8,10,6,0,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325961⟩, True.intro⟩, True.intro⟩, step325962⟩, True.intro⟩, step325963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231528 : Forces 13 101 12 [1,8,10,6,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step231529 : Forces 13 101 12 [1,8,10,6,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151602 : Forces 13 101 11 [1,8,10,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231526⟩, step231527⟩, True.intro⟩, step231528⟩, True.intro⟩, step231529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231530 : Forces 13 101 12 [1,8,0,6,10,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325964 : Forces 13 101 13 [1,8,11,6,10,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325965 : Forces 13 101 13 [1,8,11,6,10,12,4,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step325966 : Forces 13 101 13 [1,8,11,6,10,0,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325967 : Forces 13 101 13 [1,8,11,6,10,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231531 : Forces 13 101 12 [1,8,11,6,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325965⟩, True.intro⟩, step325966⟩, True.intro⟩, step325967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325968 : Forces 13 101 13 [1,8,0,6,10,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325969 : Forces 13 101 13 [1,8,12,6,10,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step325970 : Forces 13 101 13 [1,8,0,6,10,11,4,12,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step325971 : Forces 13 101 13 [1,8,0,6,10,11,4,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231532 : Forces 13 101 12 [1,8,0,6,10,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325970⟩, True.intro⟩, step325971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325972 : Forces 13 101 13 [1,8,0,6,10,0,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325973 : Forces 13 101 13 [1,8,12,6,10,0,4,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step325974 : Forces 13 101 13 [1,8,0,6,10,12,4,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step325975 : Forces 13 101 13 [1,8,0,6,10,0,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231533 : Forces 13 101 12 [1,8,0,6,10,0,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step325972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325973⟩, True.intro⟩, True.intro⟩, step325974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231534 : Forces 13 101 12 [1,8,0,6,10,0,4,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151603 : Forces 13 101 11 [1,8,0,6,10,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231531⟩, True.intro⟩, True.intro⟩, step231532⟩, True.intro⟩, step231533⟩, True.intro⟩, step231534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231535 : Forces 13 101 12 [1,8,0,6,0,10,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325976 : Forces 13 101 13 [1,8,11,6,0,10,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325977 : Forces 13 101 13 [1,8,11,6,12,10,4,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step325978 : Forces 13 101 13 [1,8,11,6,0,10,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step325979 : Forces 13 101 13 [1,8,11,6,0,10,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231536 : Forces 13 101 12 [1,8,11,6,0,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325977⟩, True.intro⟩, True.intro⟩, step325978⟩, True.intro⟩, step325979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325980 : Forces 13 101 13 [1,8,0,6,11,10,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325981 : Forces 13 101 13 [1,8,12,6,11,10,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step392296 : Forces 13 101 14 [1,8,0,6,11,10,4,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392297 : Forces 13 101 14 [1,8,13,6,11,10,4,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step392298 : Forces 13 101 14 [1,8,0,6,11,10,4,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325982 : Forces 13 101 13 [1,8,0,6,11,10,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step392296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325983 : Forces 13 101 13 [1,8,0,6,11,10,4,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231537 : Forces 13 101 12 [1,8,0,6,11,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325982⟩, True.intro⟩, step325983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325984 : Forces 13 101 13 [1,8,0,6,0,10,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325985 : Forces 13 101 13 [1,8,12,6,0,10,4,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step325986 : Forces 13 101 13 [1,8,0,6,12,10,4,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step325987 : Forces 13 101 13 [1,8,0,6,0,10,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231538 : Forces 13 101 12 [1,8,0,6,0,10,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step325984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325985⟩, True.intro⟩, step325986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231539 : Forces 13 101 12 [1,8,0,6,0,10,4,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151604 : Forces 13 101 11 [1,8,0,6,0,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231536⟩, True.intro⟩, step231537⟩, True.intro⟩, True.intro⟩, step231538⟩, True.intro⟩, step231539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231540 : Forces 13 101 12 [1,8,0,6,0,0,4,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step231541 : Forces 13 101 12 [1,8,11,6,0,0,4,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step231542 : Forces 13 101 12 [1,8,0,6,11,0,4,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step325988 : Forces 13 101 13 [1,8,0,6,0,11,4,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325989 : Forces 13 101 13 [1,8,12,6,0,11,4,10,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392299 : Forces 13 101 14 [1,8,0,6,12,11,4,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step392300 : Forces 13 101 14 [1,8,13,6,12,11,4,10,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step392301 : Forces 13 101 14 [1,8,0,6,12,11,4,10,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325990 : Forces 13 101 13 [1,8,0,6,12,11,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step392299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325991 : Forces 13 101 13 [1,8,0,6,0,11,4,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231543 : Forces 13 101 12 [1,8,0,6,0,11,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step325988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325989⟩, True.intro⟩, step325990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231544 : Forces 13 101 12 [1,8,0,6,0,0,4,10,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151605 : Forces 13 101 11 [1,8,0,6,0,0,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step231540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231541⟩, True.intro⟩, step231542⟩, step231543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231545 : Forces 13 101 12 [1,8,0,6,0,0,4,0,7,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231546 : Forces 13 101 12 [1,8,11,6,0,0,4,0,7,10,3,2] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step231547 : Forces 13 101 12 [1,8,0,6,11,0,4,0,7,10,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step231548 : Forces 13 101 12 [1,8,0,6,0,11,4,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231549 : Forces 13 101 12 [1,8,0,6,0,0,4,11,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151606 : Forces 13 101 11 [1,8,0,6,0,0,4,0,7,10,3,2] [] Required := by
  refine splitGap ?_ step231545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231546⟩, True.intro⟩, step231547⟩, step231548⟩, True.intro⟩, step231549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88990 : Forces 13 101 10 [1,8,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151602⟩, True.intro⟩, step151603⟩, step151604⟩, True.intro⟩, step151605⟩, True.intro⟩, step151606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42866 : Forces 13 101 9 [1,8,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88990
  decide +kernel

theorem step88991 : Forces 13 101 10 [1,0,8,6,0,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step231550 : Forces 13 101 12 [1,9,8,6,0,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step231551 : Forces 13 101 12 [1,9,8,6,11,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325992 : Forces 13 101 13 [1,9,8,6,0,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325993 : Forces 13 101 13 [1,9,8,6,12,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step325994 : Forces 13 101 13 [1,9,8,6,0,11,4,12,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step325995 : Forces 13 101 13 [1,9,8,6,0,11,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231552 : Forces 13 101 12 [1,9,8,6,0,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step325992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325993⟩, True.intro⟩, True.intro⟩, step325994⟩, True.intro⟩, step325995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231553 : Forces 13 101 12 [1,9,8,6,0,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step231554 : Forces 13 101 12 [1,9,8,6,0,0,4,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step151607 : Forces 13 101 11 [1,9,8,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231551⟩, step231552⟩, True.intro⟩, step231553⟩, True.intro⟩, step231554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88992 : Forces 13 101 10 [1,9,8,6,0,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151607
  decide +kernel

theorem step88993 : Forces 13 101 10 [1,0,8,6,9,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(461,p 0x19314932620e4c831439881cc3162882),(131,p 0xc98a495250722398a1cc4162882),(461,p 0xc98a493250722398a1cc4162882),(131,p 0xc98a493250722398a18c4162882),(263,p 0x21080a1082)] ?_
  decide +kernel

theorem step88994 : Forces 13 101 10 [1,0,8,6,0,9,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step151608 : Forces 13 101 11 [1,0,8,6,0,0,4,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step325996 : Forces 13 101 13 [1,10,8,6,0,0,4,9,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step325997 : Forces 13 101 13 [1,10,8,6,12,0,4,9,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325998 : Forces 13 101 13 [1,10,8,6,0,12,4,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step325999 : Forces 13 101 13 [1,10,8,6,0,0,4,9,7,12,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step231555 : Forces 13 101 12 [1,10,8,6,0,0,4,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step325996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325997⟩, step325998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151609 : Forces 13 101 11 [1,10,8,6,0,0,4,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231555
  decide +kernel

theorem step151610 : Forces 13 101 11 [1,0,8,6,10,0,4,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step151611 : Forces 13 101 11 [1,0,8,6,0,10,4,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step151612 : Forces 13 101 11 [1,0,8,6,0,0,4,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88995 : Forces 13 101 10 [1,0,8,6,0,0,4,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step151608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151609⟩, True.intro⟩, True.intro⟩, step151610⟩, step151611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88996 : Forces 13 101 10 [1,0,8,6,0,0,4,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42867 : Forces 13 101 9 [1,0,8,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88992⟩, True.intro⟩, True.intro⟩, step88993⟩, step88994⟩, True.intro⟩, step88995⟩, True.intro⟩, step88996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88997 : Forces 13 101 10 [1,0,0,6,8,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step231556 : Forces 13 101 12 [1,9,0,6,8,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326000 : Forces 13 101 13 [1,9,11,6,8,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326001 : Forces 13 101 13 [1,9,11,6,8,12,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step392302 : Forces 13 101 14 [1,9,11,6,8,0,4,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392303 : Forces 13 101 14 [1,9,11,6,8,13,4,12,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step392304 : Forces 13 101 14 [1,9,11,6,8,0,4,12,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326002 : Forces 13 101 13 [1,9,11,6,8,0,4,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step392302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326003 : Forces 13 101 13 [1,9,11,6,8,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231557 : Forces 13 101 12 [1,9,11,6,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326001⟩, True.intro⟩, step326002⟩, True.intro⟩, step326003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326004 : Forces 13 101 13 [1,9,0,6,8,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326005 : Forces 13 101 13 [1,9,12,6,8,11,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step326006 : Forces 13 101 13 [1,9,0,6,8,11,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step326007 : Forces 13 101 13 [1,9,0,6,8,11,4,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231558 : Forces 13 101 12 [1,9,0,6,8,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326006⟩, True.intro⟩, step326007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326008 : Forces 13 101 13 [1,9,0,6,8,0,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326009 : Forces 13 101 13 [1,9,12,6,8,0,4,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step326010 : Forces 13 101 13 [1,9,0,6,8,12,4,11,7,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step326011 : Forces 13 101 13 [1,9,0,6,8,0,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231559 : Forces 13 101 12 [1,9,0,6,8,0,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step326008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326009⟩, True.intro⟩, True.intro⟩, step326010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231560 : Forces 13 101 12 [1,9,0,6,8,0,4,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step151613 : Forces 13 101 11 [1,9,0,6,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231557⟩, True.intro⟩, True.intro⟩, step231558⟩, True.intro⟩, step231559⟩, True.intro⟩, step231560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88998 : Forces 13 101 10 [1,9,0,6,8,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151613
  decide +kernel

theorem step88999 : Forces 13 101 10 [1,0,9,6,8,0,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(461,p 0x19314932620e4c831439881cc3162882),(131,p 0xc98a495250722398a1cc4162882),(461,p 0xc98a493250722398a1cc4162882),(131,p 0xc98a493250722398a18c4162882),(263,p 0x21080a1082)] ?_
  decide +kernel

theorem step89000 : Forces 13 101 10 [1,0,0,6,8,9,4,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step89001 : Forces 13 101 10 [1,0,0,6,8,0,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89002 : Forces 13 101 10 [1,0,0,6,8,0,4,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42868 : Forces 13 101 9 [1,0,0,6,8,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step88997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88998⟩, step88999⟩, True.intro⟩, True.intro⟩, step89000⟩, True.intro⟩, step89001⟩, True.intro⟩, step89002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89003 : Forces 13 101 10 [1,0,0,6,0,8,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step231561 : Forces 13 101 12 [1,9,0,6,0,8,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392305 : Forces 13 101 14 [1,9,11,6,0,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392306 : Forces 13 101 14 [1,9,11,6,13,8,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step392307 : Forces 13 101 14 [1,9,11,6,0,8,4,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392308 : Forces 13 101 14 [1,9,11,6,0,8,4,0,7,13,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step326012 : Forces 13 101 13 [1,9,11,6,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392306⟩, True.intro⟩, True.intro⟩, step392307⟩, True.intro⟩, step392308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231562 : Forces 13 101 12 [1,9,11,6,0,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326012
  decide +kernel

theorem step392309 : Forces 13 101 14 [1,9,0,6,11,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392310 : Forces 13 101 14 [1,9,13,6,11,8,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step392311 : Forces 13 101 14 [1,9,0,6,11,8,4,13,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step392312 : Forces 13 101 14 [1,9,0,6,11,8,4,0,7,13,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step326013 : Forces 13 101 13 [1,9,0,6,11,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392311⟩, True.intro⟩, step392312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231563 : Forces 13 101 12 [1,9,0,6,11,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326013
  decide +kernel

theorem step392313 : Forces 13 101 14 [1,9,0,6,0,8,4,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392314 : Forces 13 101 14 [1,9,13,6,0,8,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step392315 : Forces 13 101 14 [1,9,0,6,13,8,4,11,7,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step392316 : Forces 13 101 14 [1,9,0,6,0,8,4,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326014 : Forces 13 101 13 [1,9,0,6,0,8,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step392313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392314⟩, True.intro⟩, step392315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231564 : Forces 13 101 12 [1,9,0,6,0,8,4,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326014
  decide +kernel

theorem step392317 : Forces 13 101 14 [1,9,0,6,0,8,4,0,7,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392318 : Forces 13 101 14 [1,9,13,6,0,8,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step392319 : Forces 13 101 14 [1,9,0,6,13,8,4,0,7,11,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step392320 : Forces 13 101 14 [1,9,0,6,0,8,4,13,7,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step326015 : Forces 13 101 13 [1,9,0,6,0,8,4,0,7,11,3,2] [] Required := by
  refine splitGap ?_ step392317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392318⟩, True.intro⟩, step392319⟩, True.intro⟩, True.intro⟩, step392320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231565 : Forces 13 101 12 [1,9,0,6,0,8,4,0,7,11,3,2] [] Required := by
  refine advance 5 7 ?_ step326015
  decide +kernel

theorem step151614 : Forces 13 101 11 [1,9,0,6,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231562⟩, True.intro⟩, step231563⟩, True.intro⟩, True.intro⟩, step231564⟩, True.intro⟩, step231565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89004 : Forces 13 101 10 [1,9,0,6,0,8,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151614
  decide +kernel

theorem step89005 : Forces 13 101 10 [1,0,9,6,0,8,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step89006 : Forces 13 101 10 [1,0,0,6,9,8,4,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step89007 : Forces 13 101 10 [1,0,0,6,0,8,4,9,7,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89008 : Forces 13 101 10 [1,0,0,6,0,8,4,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42869 : Forces 13 101 9 [1,0,0,6,0,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89004⟩, step89005⟩, True.intro⟩, step89006⟩, True.intro⟩, True.intro⟩, step89007⟩, True.intro⟩, step89008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89009 : Forces 13 101 10 [1,0,0,6,0,0,4,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step231566 : Forces 13 101 12 [1,9,0,6,0,0,4,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step392321 : Forces 13 101 14 [1,9,11,6,0,0,4,8,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step392322 : Forces 13 101 14 [1,9,11,6,13,0,4,8,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step392323 : Forces 13 101 14 [1,9,11,6,0,13,4,8,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step392324 : Forces 13 101 14 [1,9,11,6,0,0,4,8,7,13,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step326016 : Forces 13 101 13 [1,9,11,6,0,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step392321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392322⟩, step392323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231567 : Forces 13 101 12 [1,9,11,6,0,0,4,8,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step326016
  decide +kernel

theorem step231568 : Forces 13 101 12 [1,9,0,6,11,0,4,8,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step231569 : Forces 13 101 12 [1,9,0,6,0,11,4,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step231570 : Forces 13 101 12 [1,9,0,6,0,0,4,8,7,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151615 : Forces 13 101 11 [1,9,0,6,0,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step231566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231567⟩, True.intro⟩, step231568⟩, step231569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89010 : Forces 13 101 10 [1,9,0,6,0,0,4,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151615
  decide +kernel

theorem step89011 : Forces 13 101 10 [1,0,9,6,0,0,4,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step89012 : Forces 13 101 10 [1,0,0,6,9,0,4,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step89013 : Forces 13 101 10 [1,0,0,6,0,9,4,8,7,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89014 : Forces 13 101 10 [1,0,0,6,0,0,4,8,7,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42870 : Forces 13 101 9 [1,0,0,6,0,0,4,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step89009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89010⟩, step89011⟩, True.intro⟩, step89012⟩, step89013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42871 : Forces 13 101 9 [1,0,0,6,0,0,4,0,7,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19259 : Forces 13 101 8 [1,0,0,6,0,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42866⟩, step42867⟩, True.intro⟩, step42868⟩, step42869⟩, True.intro⟩, step42870⟩, True.intro⟩, step42871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42872 : Forces 13 101 9 [1,0,0,6,0,0,4,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step231571 : Forces 13 101 12 [1,8,0,6,0,0,4,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step231572 : Forces 13 101 12 [1,8,11,6,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step392325 : Forces 13 101 14 [1,8,0,6,11,0,4,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step392326 : Forces 13 101 14 [1,8,13,6,11,0,4,0,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c398c)] ?_
  decide +kernel

theorem step392327 : Forces 13 101 14 [1,8,0,6,11,13,4,0,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step392328 : Forces 13 101 14 [1,8,0,6,11,0,4,13,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step427187 : Forces 13 101 15 [1,8,0,6,11,0,4,0,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427188 : Forces 13 101 15 [1,8,14,6,11,0,4,0,13,7,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step427189 : Forces 13 101 15 [1,8,0,6,11,14,4,0,13,7,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step442596 : Forces 13 101 16 [1,8,0,6,11,0,4,14,13,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442597 : Forces 13 101 16 [1,8,15,6,11,0,4,14,13,7,3,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step448729 : Forces 13 101 17 [1,8,0,6,11,15,4,14,13,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448730 : Forces 13 101 17 [1,8,16,6,11,15,4,14,13,7,3,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step442598 : Forces 13 101 16 [1,8,0,6,11,15,4,14,13,7,3,2] [] Required := by
  refine splitGap ?_ step448729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427190 : Forces 13 101 15 [1,8,0,6,11,0,4,14,13,7,3,2] [] Required := by
  refine splitGap ?_ step442596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442597⟩, True.intro⟩, True.intro⟩, step442598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392329 : Forces 13 101 14 [1,8,0,6,11,0,4,0,13,7,3,2] [] Required := by
  refine splitGap ?_ step427187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427188⟩, True.intro⟩, True.intro⟩, step427189⟩, True.intro⟩, step427190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326017 : Forces 13 101 13 [1,8,0,6,11,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step392325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392326⟩, True.intro⟩, True.intro⟩, step392327⟩, True.intro⟩, step392328⟩, step392329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231573 : Forces 13 101 12 [1,8,0,6,11,0,4,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step326017
  decide +kernel

theorem step231574 : Forces 13 101 12 [1,8,0,6,0,11,4,0,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step231575 : Forces 13 101 12 [1,8,0,6,0,0,4,11,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step392330 : Forces 13 101 14 [1,8,0,6,0,0,4,0,11,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step392331 : Forces 13 101 14 [1,8,13,6,0,0,4,0,11,7,3,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step427191 : Forces 13 101 15 [1,8,0,6,13,0,4,0,11,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427192 : Forces 13 101 15 [1,8,14,6,13,0,4,0,11,7,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step427193 : Forces 13 101 15 [1,8,0,6,13,14,4,0,11,7,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step427194 : Forces 13 101 15 [1,8,0,6,13,0,4,14,11,7,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step392332 : Forces 13 101 14 [1,8,0,6,13,0,4,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step427191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427192⟩, True.intro⟩, True.intro⟩, step427193⟩, True.intro⟩, step427194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427195 : Forces 13 101 15 [1,8,0,6,0,13,4,0,11,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step427196 : Forces 13 101 15 [1,8,14,6,0,13,4,0,11,7,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step442599 : Forces 13 101 16 [1,8,0,6,14,13,4,0,11,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step442600 : Forces 13 101 16 [1,8,15,6,14,13,4,0,11,7,3,2] [] Required := by
  refine collision 1 3 8 12 23 ?_
  decide +kernel

theorem step442601 : Forces 13 101 16 [1,8,0,6,14,13,4,15,11,7,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step427197 : Forces 13 101 15 [1,8,0,6,14,13,4,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step442599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427198 : Forces 13 101 15 [1,8,0,6,0,13,4,14,11,7,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step392333 : Forces 13 101 14 [1,8,0,6,0,13,4,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step427195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427196⟩, True.intro⟩, step427197⟩, True.intro⟩, True.intro⟩, step427198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392334 : Forces 13 101 14 [1,8,0,6,0,0,4,13,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x796294824318818c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step326018 : Forces 13 101 13 [1,8,0,6,0,0,4,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step392330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392331⟩, True.intro⟩, step392332⟩, step392333⟩, True.intro⟩, step392334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231576 : Forces 13 101 12 [1,8,0,6,0,0,4,0,11,7,3,2] [] Required := by
  refine advance 9 12 ?_ step326018
  decide +kernel

theorem step151616 : Forces 13 101 11 [1,8,0,6,0,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step231571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231572⟩, True.intro⟩, step231573⟩, step231574⟩, True.intro⟩, step231575⟩, step231576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89015 : Forces 13 101 10 [1,8,0,6,0,0,4,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step151616
  decide +kernel

theorem step42873 : Forces 13 101 9 [1,8,0,6,0,0,4,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step89015
  decide +kernel

theorem step89016 : Forces 13 101 10 [1,0,8,6,0,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a2394814a3162882),(1,p 0xca64a0e44f18a4122082),(1,p 0x9a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step89017 : Forces 13 101 10 [1,9,8,6,0,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89018 : Forces 13 101 10 [1,0,8,6,9,0,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(234,p 0xcb2620e44831441881cc3162882),(1172,p 0x653250722398a18c4122082),(157,p 0x9a2420e18c60a1082),(234,p 0x22420e18c60a1082),(156,p 0x1121070a1082)] ?_
  decide +kernel

theorem step89019 : Forces 13 101 10 [1,0,8,6,0,9,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(185,p 0xcb2620e25062241481ca3162882),(1111,p 0xca64a0e21061e314814a3122082),(926,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step89020 : Forces 13 101 10 [1,0,8,6,0,0,4,9,0,7,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c9a239481ca3162882),(715,p 0x12948f14a50e1882),(714,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step89021 : Forces 13 101 10 [1,0,8,6,0,0,4,0,9,7,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42874 : Forces 13 101 9 [1,0,8,6,0,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step89016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89017⟩, True.intro⟩, True.intro⟩, step89018⟩, step89019⟩, True.intro⟩, step89020⟩, step89021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89022 : Forces 13 101 10 [1,0,0,6,8,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step89023 : Forces 13 101 10 [1,9,0,6,8,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89024 : Forces 13 101 10 [1,0,9,6,8,0,4,0,0,7,3,2] [] Required := by
  refine priced 10002 [(326,p 0xcb2620e44831439881cc3162882),(652,p 0x653250722398a1cc4122082),(218,p 0x65321071e398a18c4122082),(1087,p 0x9a2420e18c60a1082)] ?_
  decide +kernel

theorem step89025 : Forces 13 101 10 [1,0,0,6,8,9,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(517,p 0x65931071083084146962882),(345,p 0x1944841c58e1882),(862,p 0x1544841c48a1082),(690,p 0x4c842038a1082),(689,p 0x842038a1082)] ?_
  decide +kernel

theorem step89026 : Forces 13 101 10 [1,0,0,6,8,0,4,9,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step89027 : Forces 13 101 10 [1,0,0,6,8,0,4,0,9,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42875 : Forces 13 101 9 [1,0,0,6,8,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step89022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89023⟩, step89024⟩, True.intro⟩, True.intro⟩, step89025⟩, True.intro⟩, step89026⟩, step89027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42876 : Forces 13 101 9 [1,0,0,6,0,8,4,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step42877 : Forces 13 101 9 [1,0,0,6,0,0,4,8,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step42878 : Forces 13 101 9 [1,0,0,6,0,0,4,0,8,7,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19260 : Forces 13 101 8 [1,0,0,6,0,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42873⟩, step42874⟩, True.intro⟩, step42875⟩, step42876⟩, True.intro⟩, step42877⟩, step42878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19261 : Forces 13 101 8 [1,0,0,0,6,0,4,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
