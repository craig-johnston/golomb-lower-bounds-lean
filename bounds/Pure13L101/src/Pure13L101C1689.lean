import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43117 : Forces 13 101 9 [1,0,0,6,0,0,0,4,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step152520 : Forces 13 101 11 [1,8,0,6,0,0,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step327993 : Forces 13 101 13 [1,8,10,6,0,0,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step327994 : Forces 13 101 13 [1,8,10,6,12,0,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step393859 : Forces 13 101 14 [1,8,10,6,0,12,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393860 : Forces 13 101 14 [1,8,10,6,13,12,0,4,7,0,3,2] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step393861 : Forces 13 101 14 [1,8,10,6,0,12,13,4,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step393862 : Forces 13 101 14 [1,8,10,6,0,12,0,4,7,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step327995 : Forces 13 101 13 [1,8,10,6,0,12,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393860⟩, True.intro⟩, step393861⟩, True.intro⟩, True.intro⟩, step393862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327996 : Forces 13 101 13 [1,8,10,6,0,0,12,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327997 : Forces 13 101 13 [1,8,10,6,0,0,0,4,7,12,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step233111 : Forces 13 101 12 [1,8,10,6,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327994⟩, step327995⟩, step327996⟩, True.intro⟩, True.intro⟩, step327997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152521 : Forces 13 101 11 [1,8,10,6,0,0,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233111
  decide +kernel

theorem step327998 : Forces 13 101 13 [1,8,0,6,10,0,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step393863 : Forces 13 101 14 [1,8,12,6,10,0,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step393864 : Forces 13 101 14 [1,8,12,6,10,13,0,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step428057 : Forces 13 101 15 [1,8,12,6,10,0,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428058 : Forces 13 101 15 [1,8,12,6,10,14,13,4,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step428059 : Forces 13 101 15 [1,8,12,6,10,0,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393865 : Forces 13 101 14 [1,8,12,6,10,0,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393866 : Forces 13 101 14 [1,8,12,6,10,0,0,4,7,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327999 : Forces 13 101 13 [1,8,12,6,10,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393864⟩, step393865⟩, True.intro⟩, True.intro⟩, step393866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393867 : Forces 13 101 14 [1,8,0,6,10,12,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393868 : Forces 13 101 14 [1,8,13,6,10,12,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step428060 : Forces 13 101 15 [1,8,0,6,10,12,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428061 : Forces 13 101 15 [1,8,14,6,10,12,13,4,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step428062 : Forces 13 101 15 [1,8,0,6,10,12,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393869 : Forces 13 101 14 [1,8,0,6,10,12,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393870 : Forces 13 101 14 [1,8,0,6,10,12,0,4,7,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step328000 : Forces 13 101 13 [1,8,0,6,10,12,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393869⟩, True.intro⟩, True.intro⟩, step393870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328001 : Forces 13 101 13 [1,8,0,6,10,0,12,4,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step328002 : Forces 13 101 13 [1,8,0,6,10,0,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step233112 : Forces 13 101 12 [1,8,0,6,10,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327999⟩, True.intro⟩, True.intro⟩, step328000⟩, step328001⟩, True.intro⟩, True.intro⟩, step328002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152522 : Forces 13 101 11 [1,8,0,6,10,0,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233112
  decide +kernel

theorem step328003 : Forces 13 101 13 [1,8,0,6,0,10,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393871 : Forces 13 101 14 [1,8,12,6,0,10,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428063 : Forces 13 101 15 [1,8,12,6,13,10,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428064 : Forces 13 101 15 [1,8,12,6,13,10,14,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step428065 : Forces 13 101 15 [1,8,12,6,13,10,0,4,7,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393872 : Forces 13 101 14 [1,8,12,6,13,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428064⟩, True.intro⟩, True.intro⟩, step428065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393873 : Forces 13 101 14 [1,8,12,6,0,10,13,4,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step393874 : Forces 13 101 14 [1,8,12,6,0,10,0,4,7,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328004 : Forces 13 101 13 [1,8,12,6,0,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393872⟩, True.intro⟩, step393873⟩, True.intro⟩, True.intro⟩, step393874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393875 : Forces 13 101 14 [1,8,0,6,12,10,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393876 : Forces 13 101 14 [1,8,13,6,12,10,0,4,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step428066 : Forces 13 101 15 [1,8,0,6,12,10,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428067 : Forces 13 101 15 [1,8,14,6,12,10,13,4,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step428068 : Forces 13 101 15 [1,8,0,6,12,10,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393877 : Forces 13 101 14 [1,8,0,6,12,10,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step428066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393878 : Forces 13 101 14 [1,8,0,6,12,10,0,4,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328005 : Forces 13 101 13 [1,8,0,6,12,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393877⟩, True.intro⟩, True.intro⟩, step393878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393879 : Forces 13 101 14 [1,8,0,6,0,10,12,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393880 : Forces 13 101 14 [1,8,13,6,0,10,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step393881 : Forces 13 101 14 [1,8,0,6,13,10,12,4,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393882 : Forces 13 101 14 [1,8,0,6,0,10,12,4,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step328006 : Forces 13 101 13 [1,8,0,6,0,10,12,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393880⟩, True.intro⟩, step393881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328007 : Forces 13 101 13 [1,8,0,6,0,10,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233113 : Forces 13 101 12 [1,8,0,6,0,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328004⟩, True.intro⟩, step328005⟩, True.intro⟩, step328006⟩, True.intro⟩, True.intro⟩, step328007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152523 : Forces 13 101 11 [1,8,0,6,0,10,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233113
  decide +kernel

theorem step328008 : Forces 13 101 13 [1,8,0,6,0,0,10,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step328009 : Forces 13 101 13 [1,8,12,6,0,0,10,4,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step328010 : Forces 13 101 13 [1,8,0,6,12,0,10,4,7,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step328011 : Forces 13 101 13 [1,8,0,6,0,12,10,4,7,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x64c5246290314726414834518828c2),(770,p 0x32629231481e31482c418820c2),(2051,p 0x529418c6)] ?_
  decide +kernel

theorem step328012 : Forces 13 101 13 [1,8,0,6,0,0,10,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step233114 : Forces 13 101 12 [1,8,0,6,0,0,10,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328009⟩, True.intro⟩, step328010⟩, step328011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152524 : Forces 13 101 11 [1,8,0,6,0,0,10,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233114
  decide +kernel

theorem step152525 : Forces 13 101 11 [1,8,0,6,0,0,0,4,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step89648 : Forces 13 101 10 [1,8,0,6,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152521⟩, True.intro⟩, step152522⟩, step152523⟩, step152524⟩, True.intro⟩, True.intro⟩, step152525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43118 : Forces 13 101 9 [1,8,0,6,0,0,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89648
  decide +kernel

theorem step89649 : Forces 13 101 10 [1,0,8,6,0,0,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step89650 : Forces 13 101 10 [1,9,8,6,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154d118a40c51852882942),(527,p 0x64c52462904d33462902946),(2105,p 0x79a294a)] ?_
  decide +kernel

theorem step89651 : Forces 13 101 10 [1,0,8,6,9,0,0,4,7,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step89652 : Forces 13 101 10 [1,0,8,6,0,9,0,4,7,0,3,2] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e622394818a3162882),(357,p 0x19314918a41324e622314818a3162882),(357,p 0x19314918a41324e61e314818a3122082),(1072,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step89653 : Forces 13 101 10 [1,0,8,6,0,0,9,4,7,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89654 : Forces 13 101 10 [1,0,8,6,0,0,0,4,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43119 : Forces 13 101 9 [1,0,8,6,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89650⟩, True.intro⟩, True.intro⟩, step89651⟩, step89652⟩, step89653⟩, True.intro⟩, True.intro⟩, step89654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43120 : Forces 13 101 9 [1,0,0,6,8,0,0,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step89655 : Forces 13 101 10 [1,0,0,6,0,8,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step328013 : Forces 13 101 13 [1,9,0,6,0,8,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393883 : Forces 13 101 14 [1,9,12,6,0,8,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step393884 : Forces 13 101 14 [1,9,12,6,13,8,0,4,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step393885 : Forces 13 101 14 [1,9,12,6,0,8,13,4,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step393886 : Forces 13 101 14 [1,9,12,6,0,8,0,4,7,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328014 : Forces 13 101 13 [1,9,12,6,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393884⟩, True.intro⟩, step393885⟩, True.intro⟩, True.intro⟩, step393886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328015 : Forces 13 101 13 [1,9,0,6,12,8,0,4,7,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c834518828c2),(625,p 0xc98a48c520992730839439c834518828c2),(313,p 0x64c52462904c939841ca2c418820c2)] ?_
  decide +kernel

theorem step393887 : Forces 13 101 14 [1,9,0,6,0,8,12,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393888 : Forces 13 101 14 [1,9,13,6,0,8,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step393889 : Forces 13 101 14 [1,9,0,6,13,8,12,4,7,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step393890 : Forces 13 101 14 [1,9,0,6,0,8,12,4,7,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step328016 : Forces 13 101 13 [1,9,0,6,0,8,12,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393888⟩, True.intro⟩, step393889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328017 : Forces 13 101 13 [1,9,0,6,0,8,0,4,7,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233115 : Forces 13 101 12 [1,9,0,6,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step328013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328014⟩, True.intro⟩, step328015⟩, True.intro⟩, step328016⟩, True.intro⟩, True.intro⟩, step328017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152526 : Forces 13 101 11 [1,9,0,6,0,8,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step233115
  decide +kernel

theorem step89656 : Forces 13 101 10 [1,9,0,6,0,8,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152526
  decide +kernel

theorem step89657 : Forces 13 101 10 [1,0,9,6,0,8,0,4,7,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step89658 : Forces 13 101 10 [1,0,0,6,9,8,0,4,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89659 : Forces 13 101 10 [1,0,0,6,0,8,9,4,7,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89660 : Forces 13 101 10 [1,0,0,6,0,8,0,4,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43121 : Forces 13 101 9 [1,0,0,6,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89656⟩, step89657⟩, True.intro⟩, step89658⟩, True.intro⟩, step89659⟩, True.intro⟩, True.intro⟩, step89660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43122 : Forces 13 101 9 [1,0,0,6,0,0,8,4,7,0,3,2] [] Required := by
  refine priced 10000 [(638,p 0x326292314818a3934c82906962882),(213,p 0x326292314816a3934472905922082),(213,p 0x731838a1082),(1596,p 0x38a1082)] ?_
  decide +kernel

theorem step43123 : Forces 13 101 9 [1,0,0,6,0,0,0,4,7,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19316 : Forces 13 101 8 [1,0,0,6,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step43117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43118⟩, step43119⟩, True.intro⟩, step43120⟩, step43121⟩, step43122⟩, True.intro⟩, True.intro⟩, step43123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43124 : Forces 13 101 9 [1,0,0,6,0,0,0,4,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step43125 : Forces 13 101 9 [1,8,0,6,0,0,0,4,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0x1931282689e31482c418820c2),(2,p 0xf34529418c6),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step89661 : Forces 13 101 10 [1,0,8,6,0,0,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a2394814a3162882),(1,p 0xc92941344f18a4122082),(1,p 0x99294113cd14a40e1882)] ?_
  decide +kernel

theorem step89662 : Forces 13 101 10 [1,9,8,6,0,0,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89663 : Forces 13 101 10 [1,0,8,6,9,0,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc989413448314318818c3162882),(556,p 0x1118c60a1082),(555,p 0x22318c)] ?_
  decide +kernel

theorem step233116 : Forces 13 101 12 [1,0,8,6,0,9,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233117 : Forces 13 101 12 [1,11,8,6,0,9,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233118 : Forces 13 101 12 [1,0,8,6,11,9,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step233119 : Forces 13 101 12 [1,0,8,6,0,9,11,4,0,7,3,2] [] Required := by
  refine priced 10000 [(926,p 0x326250252722314818a3122082),(185,p 0x32625025271a314814a3122082),(1667,p 0x14a50a1082)] ?_
  decide +kernel

theorem step233120 : Forces 13 101 12 [1,0,8,6,0,9,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step152527 : Forces 13 101 11 [1,0,8,6,0,9,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233117⟩, True.intro⟩, True.intro⟩, step233118⟩, True.intro⟩, step233119⟩, True.intro⟩, step233120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89664 : Forces 13 101 10 [1,0,8,6,0,9,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152527
  decide +kernel

theorem step89665 : Forces 13 101 10 [1,0,8,6,0,0,9,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98940949c89e314814a3122082),(1667,p 0xd14a50a1082),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step89666 : Forces 13 101 10 [1,0,8,6,0,0,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a2394814a3162882),(1,p 0x1344f18a4122082),(1,p 0x113cd14a40e1882)] ?_
  decide +kernel

theorem step43126 : Forces 13 101 9 [1,0,8,6,0,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89662⟩, True.intro⟩, True.intro⟩, step89663⟩, step89664⟩, step89665⟩, True.intro⟩, step89666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43127 : Forces 13 101 9 [1,0,0,6,8,0,0,4,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1931282a89062883106962882),(1667,p 0x4a523c631838a1082)] ?_
  decide +kernel

theorem step89667 : Forces 13 101 10 [1,0,0,6,0,8,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step89668 : Forces 13 101 10 [1,9,0,6,0,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step233121 : Forces 13 101 12 [1,0,9,6,0,8,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233122 : Forces 13 101 12 [1,11,9,6,0,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step233123 : Forces 13 101 12 [1,0,9,6,11,8,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step233124 : Forces 13 101 12 [1,0,9,6,0,8,11,4,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step233125 : Forces 13 101 12 [1,0,9,6,0,8,0,4,11,7,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step152528 : Forces 13 101 11 [1,0,9,6,0,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step233121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233122⟩, True.intro⟩, True.intro⟩, step233123⟩, True.intro⟩, step233124⟩, True.intro⟩, step233125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89669 : Forces 13 101 10 [1,0,9,6,0,8,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152528
  decide +kernel

theorem step89670 : Forces 13 101 10 [1,0,0,6,9,8,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941320e61072873906922082),(1111,p 0x739c38a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step89671 : Forces 13 101 10 [1,0,0,6,0,8,9,4,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c524c4482906962882),(2,p 0x4a522c529048a1082),(2,p 0x12948529448a1082),(2,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step89672 : Forces 13 101 10 [1,0,0,6,0,8,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step43128 : Forces 13 101 9 [1,0,0,6,0,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89668⟩, step89669⟩, True.intro⟩, step89670⟩, True.intro⟩, step89671⟩, True.intro⟩, step89672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43129 : Forces 13 101 9 [1,0,0,6,0,0,8,4,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step43130 : Forces 13 101 9 [1,0,0,6,0,0,0,4,8,7,3,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step19317 : Forces 13 101 8 [1,0,0,6,0,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step43124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43125⟩, step43126⟩, True.intro⟩, step43127⟩, step43128⟩, step43129⟩, True.intro⟩, step43130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19318 : Forces 13 101 8 [1,0,0,0,6,0,0,4,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step89673 : Forces 13 101 10 [1,7,0,0,6,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step152529 : Forces 13 101 11 [1,7,9,0,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step152530 : Forces 13 101 11 [1,7,9,10,6,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step152531 : Forces 13 101 11 [1,7,9,0,6,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step233126 : Forces 13 101 12 [1,7,9,0,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step233127 : Forces 13 101 12 [1,7,9,11,6,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233128 : Forces 13 101 12 [1,7,9,0,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step328018 : Forces 13 101 13 [1,7,9,0,6,0,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393891 : Forces 13 101 14 [1,7,9,12,6,0,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393892 : Forces 13 101 14 [1,7,9,12,6,13,10,4,11,0,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step393893 : Forces 13 101 14 [1,7,9,12,6,0,10,4,11,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328019 : Forces 13 101 13 [1,7,9,12,6,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393894 : Forces 13 101 14 [1,7,9,0,6,12,10,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step393895 : Forces 13 101 14 [1,7,9,13,6,12,10,4,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step393896 : Forces 13 101 14 [1,7,9,0,6,12,10,4,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328020 : Forces 13 101 13 [1,7,9,0,6,12,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328021 : Forces 13 101 13 [1,7,9,0,6,0,10,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233129 : Forces 13 101 12 [1,7,9,0,6,0,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328019⟩, True.intro⟩, step328020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233130 : Forces 13 101 12 [1,7,9,0,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152532 : Forces 13 101 11 [1,7,9,0,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233127⟩, True.intro⟩, step233128⟩, True.intro⟩, True.intro⟩, step233129⟩, step233130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233131 : Forces 13 101 12 [1,7,9,0,6,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step233132 : Forces 13 101 12 [1,7,9,11,6,0,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233133 : Forces 13 101 12 [1,7,9,0,6,11,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step328022 : Forces 13 101 13 [1,7,9,0,6,0,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393897 : Forces 13 101 14 [1,7,9,12,6,0,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393898 : Forces 13 101 14 [1,7,9,12,6,13,11,4,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step393899 : Forces 13 101 14 [1,7,9,12,6,0,11,4,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step328023 : Forces 13 101 13 [1,7,9,12,6,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393900 : Forces 13 101 14 [1,7,9,0,6,12,11,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step393901 : Forces 13 101 14 [1,7,9,13,6,12,11,4,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step393902 : Forces 13 101 14 [1,7,9,0,6,12,11,4,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step328024 : Forces 13 101 13 [1,7,9,0,6,12,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328025 : Forces 13 101 13 [1,7,9,0,6,0,11,4,10,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233134 : Forces 13 101 12 [1,7,9,0,6,0,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328023⟩, True.intro⟩, step328024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233135 : Forces 13 101 12 [1,7,9,0,6,0,0,4,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152533 : Forces 13 101 11 [1,7,9,0,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233132⟩, True.intro⟩, step233133⟩, step233134⟩, True.intro⟩, True.intro⟩, step233135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152534 : Forces 13 101 11 [1,7,9,0,6,0,0,4,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step89674 : Forces 13 101 10 [1,7,9,0,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152530⟩, True.intro⟩, step152531⟩, step152532⟩, True.intro⟩, step152533⟩, step152534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152535 : Forces 13 101 11 [1,7,0,9,6,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step233136 : Forces 13 101 12 [1,7,10,9,6,0,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step233137 : Forces 13 101 12 [1,7,10,9,6,11,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233138 : Forces 13 101 12 [1,7,10,9,6,0,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step233139 : Forces 13 101 12 [1,7,10,9,6,0,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233140 : Forces 13 101 12 [1,7,10,9,6,0,0,4,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step152536 : Forces 13 101 11 [1,7,10,9,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233137⟩, step233138⟩, True.intro⟩, step233139⟩, step233140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233141 : Forces 13 101 12 [1,7,0,9,6,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step328026 : Forces 13 101 13 [1,7,11,9,6,10,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step328027 : Forces 13 101 13 [1,7,11,9,6,10,12,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328028 : Forces 13 101 13 [1,7,11,9,6,10,0,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328029 : Forces 13 101 13 [1,7,11,9,6,10,0,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step233142 : Forces 13 101 12 [1,7,11,9,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328027⟩, True.intro⟩, step328028⟩, step328029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233143 : Forces 13 101 12 [1,7,0,9,6,10,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step233144 : Forces 13 101 12 [1,7,0,9,6,10,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233145 : Forces 13 101 12 [1,7,0,9,6,10,0,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152537 : Forces 13 101 11 [1,7,0,9,6,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233143⟩, True.intro⟩, step233144⟩, step233145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233146 : Forces 13 101 12 [1,7,0,9,6,0,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step328030 : Forces 13 101 13 [1,7,11,9,6,0,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step328031 : Forces 13 101 13 [1,7,11,9,6,12,10,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step328032 : Forces 13 101 13 [1,7,11,9,6,0,10,4,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step328033 : Forces 13 101 13 [1,7,11,9,6,0,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step233147 : Forces 13 101 12 [1,7,11,9,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328031⟩, True.intro⟩, True.intro⟩, step328032⟩, step328033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328034 : Forces 13 101 13 [1,7,0,9,6,11,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328035 : Forces 13 101 13 [1,7,12,9,6,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step328036 : Forces 13 101 13 [1,7,0,9,6,11,10,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328037 : Forces 13 101 13 [1,7,0,9,6,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233148 : Forces 13 101 12 [1,7,0,9,6,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328036⟩, step328037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233149 : Forces 13 101 12 [1,7,0,9,6,0,10,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step233150 : Forces 13 101 12 [1,7,0,9,6,0,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152538 : Forces 13 101 11 [1,7,0,9,6,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233147⟩, True.intro⟩, True.intro⟩, step233148⟩, True.intro⟩, True.intro⟩, step233149⟩, step233150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233151 : Forces 13 101 12 [1,7,0,9,6,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step328038 : Forces 13 101 13 [1,7,11,9,6,0,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step328039 : Forces 13 101 13 [1,7,11,9,6,12,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328040 : Forces 13 101 13 [1,7,11,9,6,0,12,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step328041 : Forces 13 101 13 [1,7,11,9,6,0,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step233152 : Forces 13 101 12 [1,7,11,9,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328039⟩, step328040⟩, True.intro⟩, True.intro⟩, step328041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328042 : Forces 13 101 13 [1,7,0,9,6,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328043 : Forces 13 101 13 [1,7,12,9,6,11,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328044 : Forces 13 101 13 [1,7,0,9,6,11,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328045 : Forces 13 101 13 [1,7,0,9,6,11,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233153 : Forces 13 101 12 [1,7,0,9,6,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328044⟩, True.intro⟩, True.intro⟩, step328045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233154 : Forces 13 101 12 [1,7,0,9,6,0,11,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step233155 : Forces 13 101 12 [1,7,0,9,6,0,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152539 : Forces 13 101 11 [1,7,0,9,6,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233152⟩, True.intro⟩, True.intro⟩, step233153⟩, step233154⟩, True.intro⟩, True.intro⟩, step233155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152540 : Forces 13 101 11 [1,7,0,9,6,0,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89675 : Forces 13 101 10 [1,7,0,9,6,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152536⟩, True.intro⟩, True.intro⟩, step152537⟩, step152538⟩, True.intro⟩, step152539⟩, step152540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152541 : Forces 13 101 11 [1,7,0,0,6,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step233156 : Forces 13 101 12 [1,7,10,0,6,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233157 : Forces 13 101 12 [1,7,10,11,6,9,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step233158 : Forces 13 101 12 [1,7,10,0,6,9,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233159 : Forces 13 101 12 [1,7,10,0,6,9,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step328046 : Forces 13 101 13 [1,7,10,0,6,9,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step328047 : Forces 13 101 13 [1,7,10,12,6,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328048 : Forces 13 101 13 [1,7,10,0,6,9,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328049 : Forces 13 101 13 [1,7,10,0,6,9,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233160 : Forces 13 101 12 [1,7,10,0,6,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328047⟩, True.intro⟩, True.intro⟩, step328048⟩, True.intro⟩, step328049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152542 : Forces 13 101 11 [1,7,10,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233157⟩, True.intro⟩, True.intro⟩, step233158⟩, True.intro⟩, step233159⟩, step233160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233161 : Forces 13 101 12 [1,7,0,10,6,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step328050 : Forces 13 101 13 [1,7,11,10,6,9,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step328051 : Forces 13 101 13 [1,7,11,10,6,9,12,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step328052 : Forces 13 101 13 [1,7,11,10,6,9,0,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step328053 : Forces 13 101 13 [1,7,11,10,6,9,0,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step233162 : Forces 13 101 12 [1,7,11,10,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328051⟩, True.intro⟩, step328052⟩, step328053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233163 : Forces 13 101 12 [1,7,0,10,6,9,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233164 : Forces 13 101 12 [1,7,0,10,6,9,0,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step233165 : Forces 13 101 12 [1,7,0,10,6,9,0,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152543 : Forces 13 101 11 [1,7,0,10,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233163⟩, True.intro⟩, step233164⟩, step233165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233166 : Forces 13 101 12 [1,7,0,0,6,9,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step233167 : Forces 13 101 12 [1,7,11,0,6,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step328054 : Forces 13 101 13 [1,7,0,11,6,9,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328055 : Forces 13 101 13 [1,7,12,11,6,9,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step328056 : Forces 13 101 13 [1,7,0,11,6,9,10,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328057 : Forces 13 101 13 [1,7,0,11,6,9,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233168 : Forces 13 101 12 [1,7,0,11,6,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328056⟩, step328057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233169 : Forces 13 101 12 [1,7,0,0,6,9,10,4,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step233170 : Forces 13 101 12 [1,7,0,0,6,9,10,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152544 : Forces 13 101 11 [1,7,0,0,6,9,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233167⟩, step233168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233169⟩, step233170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233171 : Forces 13 101 12 [1,7,0,0,6,9,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328058 : Forces 13 101 13 [1,7,11,0,6,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328059 : Forces 13 101 13 [1,7,11,12,6,9,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step393903 : Forces 13 101 14 [1,7,11,0,6,9,12,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step393904 : Forces 13 101 14 [1,7,11,13,6,9,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step393905 : Forces 13 101 14 [1,7,11,0,6,9,12,4,10,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step328060 : Forces 13 101 13 [1,7,11,0,6,9,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328061 : Forces 13 101 13 [1,7,11,0,6,9,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step233172 : Forces 13 101 12 [1,7,11,0,6,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328059⟩, True.intro⟩, True.intro⟩, step328060⟩, True.intro⟩, True.intro⟩, step328061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328062 : Forces 13 101 13 [1,7,0,11,6,9,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393906 : Forces 13 101 14 [1,7,12,11,6,9,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step393907 : Forces 13 101 14 [1,7,12,11,6,9,13,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step393908 : Forces 13 101 14 [1,7,12,11,6,9,0,4,10,13,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step328063 : Forces 13 101 13 [1,7,12,11,6,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393907⟩, True.intro⟩, True.intro⟩, step393908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328064 : Forces 13 101 13 [1,7,0,11,6,9,12,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step328065 : Forces 13 101 13 [1,7,0,11,6,9,0,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233173 : Forces 13 101 12 [1,7,0,11,6,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328064⟩, True.intro⟩, True.intro⟩, step328065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233174 : Forces 13 101 12 [1,7,0,0,6,9,11,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step233175 : Forces 13 101 12 [1,7,0,0,6,9,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152545 : Forces 13 101 11 [1,7,0,0,6,9,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233172⟩, step233173⟩, True.intro⟩, True.intro⟩, step233174⟩, True.intro⟩, True.intro⟩, step233175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152546 : Forces 13 101 11 [1,7,0,0,6,9,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89676 : Forces 13 101 10 [1,7,0,0,6,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152542⟩, step152543⟩, True.intro⟩, True.intro⟩, step152544⟩, True.intro⟩, step152545⟩, step152546⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
