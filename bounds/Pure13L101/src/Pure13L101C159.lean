import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24237 : Forces 13 101 9 [1,2,0,0,0,0,0,7,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step24238 : Forces 13 101 9 [1,2,8,0,0,0,0,7,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54336 : Forces 13 101 10 [1,2,0,8,0,0,0,7,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step54337 : Forces 13 101 10 [1,2,9,8,0,0,0,7,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step54338 : Forces 13 101 10 [1,2,0,8,9,0,0,7,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170891 : Forces 13 101 12 [1,2,0,8,0,9,0,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170892 : Forces 13 101 12 [1,2,11,8,0,9,0,7,5,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step350994 : Forces 13 101 14 [1,2,0,8,11,9,0,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step350995 : Forces 13 101 14 [1,2,13,8,11,9,0,7,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step350996 : Forces 13 101 14 [1,2,0,8,11,9,13,7,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step350997 : Forces 13 101 14 [1,2,0,8,11,9,0,7,5,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step258590 : Forces 13 101 13 [1,2,0,8,11,9,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step350994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350996⟩, True.intro⟩, True.intro⟩, step350997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170893 : Forces 13 101 12 [1,2,0,8,11,9,0,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258590
  decide +kernel

theorem step350998 : Forces 13 101 14 [1,2,0,8,0,9,11,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350999 : Forces 13 101 14 [1,2,13,8,0,9,11,7,5,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step404857 : Forces 13 101 15 [1,2,0,8,13,9,11,7,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404858 : Forces 13 101 15 [1,2,14,8,13,9,11,7,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step404859 : Forces 13 101 15 [1,2,0,8,13,9,11,7,5,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step351000 : Forces 13 101 14 [1,2,0,8,13,9,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step404857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351001 : Forces 13 101 14 [1,2,0,8,0,9,11,7,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258591 : Forces 13 101 13 [1,2,0,8,0,9,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step350998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350999⟩, True.intro⟩, step351000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170894 : Forces 13 101 12 [1,2,0,8,0,9,11,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258591
  decide +kernel

theorem step170895 : Forces 13 101 12 [1,2,0,8,0,9,0,7,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105270 : Forces 13 101 11 [1,2,0,8,0,9,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170892⟩, True.intro⟩, step170893⟩, True.intro⟩, step170894⟩, True.intro⟩, True.intro⟩, step170895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54339 : Forces 13 101 10 [1,2,0,8,0,9,0,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105270
  decide +kernel

theorem step170896 : Forces 13 101 12 [1,2,0,8,0,0,9,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170897 : Forces 13 101 12 [1,2,11,8,0,0,9,7,5,0,6,4] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step170898 : Forces 13 101 12 [1,2,0,8,11,0,9,7,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step351002 : Forces 13 101 14 [1,2,0,8,0,11,9,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step351003 : Forces 13 101 14 [1,2,13,8,0,11,9,7,5,0,6,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step351004 : Forces 13 101 14 [1,2,0,8,13,11,9,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step351005 : Forces 13 101 14 [1,2,0,8,0,11,9,7,5,13,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258592 : Forces 13 101 13 [1,2,0,8,0,11,9,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351003⟩, True.intro⟩, step351004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170899 : Forces 13 101 12 [1,2,0,8,0,11,9,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258592
  decide +kernel

theorem step170900 : Forces 13 101 12 [1,2,0,8,0,0,9,7,5,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step105271 : Forces 13 101 11 [1,2,0,8,0,0,9,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170897⟩, True.intro⟩, step170898⟩, step170899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54340 : Forces 13 101 10 [1,2,0,8,0,0,9,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105271
  decide +kernel

theorem step54341 : Forces 13 101 10 [1,2,0,8,0,0,0,7,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24239 : Forces 13 101 9 [1,2,0,8,0,0,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step54336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54337⟩, True.intro⟩, step54338⟩, step54339⟩, step54340⟩, True.intro⟩, True.intro⟩, step54341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54342 : Forces 13 101 10 [1,2,0,0,8,0,0,7,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54343 : Forces 13 101 10 [1,2,9,0,8,0,0,7,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step54344 : Forces 13 101 10 [1,2,0,9,8,0,0,7,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170901 : Forces 13 101 12 [1,2,0,0,8,9,0,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170902 : Forces 13 101 12 [1,2,11,0,8,9,0,7,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step170903 : Forces 13 101 12 [1,2,0,11,8,9,0,7,5,0,6,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step170904 : Forces 13 101 12 [1,2,0,0,8,9,11,7,5,0,6,4] [] Required := by
  refine priced 41 [(2,p 0x326292314814a38f34518828c2),(2,p 0x326292314814a38d2c518828c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170905 : Forces 13 101 12 [1,2,0,0,8,9,0,7,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105272 : Forces 13 101 11 [1,2,0,0,8,9,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170902⟩, step170903⟩, True.intro⟩, True.intro⟩, step170904⟩, True.intro⟩, True.intro⟩, step170905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54345 : Forces 13 101 10 [1,2,0,0,8,9,0,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105272
  decide +kernel

theorem step54346 : Forces 13 101 10 [1,2,0,0,8,0,9,7,5,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step54347 : Forces 13 101 10 [1,2,0,0,8,0,0,7,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24240 : Forces 13 101 9 [1,2,0,0,8,0,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step54342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54343⟩, step54344⟩, True.intro⟩, step54345⟩, step54346⟩, True.intro⟩, True.intro⟩, step54347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54348 : Forces 13 101 10 [1,2,0,0,0,8,0,7,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54349 : Forces 13 101 10 [1,2,9,0,0,8,0,7,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step170906 : Forces 13 101 12 [1,2,0,9,0,8,0,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170907 : Forces 13 101 12 [1,2,11,9,0,8,0,7,5,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step351006 : Forces 13 101 14 [1,2,0,9,11,8,0,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step351007 : Forces 13 101 14 [1,2,13,9,11,8,0,7,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step351008 : Forces 13 101 14 [1,2,0,9,11,8,13,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351009 : Forces 13 101 14 [1,2,0,9,11,8,0,7,5,13,6,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step258593 : Forces 13 101 13 [1,2,0,9,11,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351008⟩, True.intro⟩, True.intro⟩, step351009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170908 : Forces 13 101 12 [1,2,0,9,11,8,0,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258593
  decide +kernel

theorem step351010 : Forces 13 101 14 [1,2,0,9,0,8,11,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step404860 : Forces 13 101 15 [1,2,13,9,0,8,11,7,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step404861 : Forces 13 101 15 [1,2,13,9,14,8,11,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step404862 : Forces 13 101 15 [1,2,13,9,0,8,11,7,5,14,6,4] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step351011 : Forces 13 101 14 [1,2,13,9,0,8,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step404860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404863 : Forces 13 101 15 [1,2,0,9,13,8,11,7,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404864 : Forces 13 101 15 [1,2,14,9,13,8,11,7,5,0,6,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step404865 : Forces 13 101 15 [1,2,0,9,13,8,11,7,5,14,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351012 : Forces 13 101 14 [1,2,0,9,13,8,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step404863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351013 : Forces 13 101 14 [1,2,0,9,0,8,11,7,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258594 : Forces 13 101 13 [1,2,0,9,0,8,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351011⟩, True.intro⟩, step351012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170909 : Forces 13 101 12 [1,2,0,9,0,8,11,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258594
  decide +kernel

theorem step170910 : Forces 13 101 12 [1,2,0,9,0,8,0,7,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105273 : Forces 13 101 11 [1,2,0,9,0,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170907⟩, True.intro⟩, step170908⟩, True.intro⟩, step170909⟩, True.intro⟩, True.intro⟩, step170910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54350 : Forces 13 101 10 [1,2,0,9,0,8,0,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105273
  decide +kernel

theorem step170911 : Forces 13 101 12 [1,2,0,0,9,8,0,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170912 : Forces 13 101 12 [1,2,11,0,9,8,0,7,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step351014 : Forces 13 101 14 [1,2,0,11,9,8,0,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step351015 : Forces 13 101 14 [1,2,13,11,9,8,0,7,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step351016 : Forces 13 101 14 [1,2,0,11,9,8,13,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351017 : Forces 13 101 14 [1,2,0,11,9,8,0,7,5,13,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258595 : Forces 13 101 13 [1,2,0,11,9,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351016⟩, True.intro⟩, True.intro⟩, step351017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170913 : Forces 13 101 12 [1,2,0,11,9,8,0,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258595
  decide +kernel

theorem step351018 : Forces 13 101 14 [1,2,0,0,9,8,11,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step404866 : Forces 13 101 15 [1,2,13,0,9,8,11,7,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step404867 : Forces 13 101 15 [1,2,13,14,9,8,11,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step404868 : Forces 13 101 15 [1,2,13,0,9,8,11,7,5,14,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351019 : Forces 13 101 14 [1,2,13,0,9,8,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step404866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351020 : Forces 13 101 14 [1,2,0,13,9,8,11,7,5,0,6,4] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step351021 : Forces 13 101 14 [1,2,0,0,9,8,11,7,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258596 : Forces 13 101 13 [1,2,0,0,9,8,11,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351019⟩, step351020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170914 : Forces 13 101 12 [1,2,0,0,9,8,11,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258596
  decide +kernel

theorem step170915 : Forces 13 101 12 [1,2,0,0,9,8,0,7,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105274 : Forces 13 101 11 [1,2,0,0,9,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170912⟩, step170913⟩, True.intro⟩, True.intro⟩, step170914⟩, True.intro⟩, True.intro⟩, step170915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54351 : Forces 13 101 10 [1,2,0,0,9,8,0,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105274
  decide +kernel

theorem step170916 : Forces 13 101 12 [1,2,0,0,0,8,9,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170917 : Forces 13 101 12 [1,2,11,0,0,8,9,7,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step351022 : Forces 13 101 14 [1,2,0,11,0,8,9,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step351023 : Forces 13 101 14 [1,2,13,11,0,8,9,7,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step351024 : Forces 13 101 14 [1,2,0,11,13,8,9,7,5,0,6,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step351025 : Forces 13 101 14 [1,2,0,11,0,8,9,7,5,13,6,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step258597 : Forces 13 101 13 [1,2,0,11,0,8,9,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351023⟩, True.intro⟩, step351024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170918 : Forces 13 101 12 [1,2,0,11,0,8,9,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258597
  decide +kernel

theorem step170919 : Forces 13 101 12 [1,2,0,0,11,8,9,7,5,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170920 : Forces 13 101 12 [1,2,0,0,0,8,9,7,5,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step105275 : Forces 13 101 11 [1,2,0,0,0,8,9,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170917⟩, step170918⟩, step170919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54352 : Forces 13 101 10 [1,2,0,0,0,8,9,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105275
  decide +kernel

theorem step54353 : Forces 13 101 10 [1,2,0,0,0,8,0,7,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24241 : Forces 13 101 9 [1,2,0,0,0,8,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step54348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54349⟩, step54350⟩, step54351⟩, True.intro⟩, step54352⟩, True.intro⟩, True.intro⟩, step54353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54354 : Forces 13 101 10 [1,2,0,0,0,0,8,7,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step54355 : Forces 13 101 10 [1,2,9,0,0,0,8,7,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step170921 : Forces 13 101 12 [1,2,0,9,0,0,8,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170922 : Forces 13 101 12 [1,2,11,9,0,0,8,7,5,0,6,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step170923 : Forces 13 101 12 [1,2,0,9,11,0,8,7,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step351026 : Forces 13 101 14 [1,2,0,9,0,11,8,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step351027 : Forces 13 101 14 [1,2,13,9,0,11,8,7,5,0,6,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step404869 : Forces 13 101 15 [1,2,0,9,13,11,8,7,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404870 : Forces 13 101 15 [1,2,14,9,13,11,8,7,5,0,6,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step404871 : Forces 13 101 15 [1,2,0,9,13,11,8,7,5,14,6,4] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step351028 : Forces 13 101 14 [1,2,0,9,13,11,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step404869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351029 : Forces 13 101 14 [1,2,0,9,0,11,8,7,5,13,6,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step258598 : Forces 13 101 13 [1,2,0,9,0,11,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351027⟩, True.intro⟩, step351028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170924 : Forces 13 101 12 [1,2,0,9,0,11,8,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258598
  decide +kernel

theorem step170925 : Forces 13 101 12 [1,2,0,9,0,0,8,7,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step105276 : Forces 13 101 11 [1,2,0,9,0,0,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170922⟩, True.intro⟩, step170923⟩, step170924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54356 : Forces 13 101 10 [1,2,0,9,0,0,8,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105276
  decide +kernel

theorem step54357 : Forces 13 101 10 [1,2,0,0,9,0,8,7,5,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step170926 : Forces 13 101 12 [1,2,0,0,0,9,8,7,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170927 : Forces 13 101 12 [1,2,11,0,0,9,8,7,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step351030 : Forces 13 101 14 [1,2,0,11,0,9,8,7,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step351031 : Forces 13 101 14 [1,2,13,11,0,9,8,7,5,0,6,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step351032 : Forces 13 101 14 [1,2,0,11,13,9,8,7,5,0,6,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step351033 : Forces 13 101 14 [1,2,0,11,0,9,8,7,5,13,6,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step258599 : Forces 13 101 13 [1,2,0,11,0,9,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step351030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351031⟩, True.intro⟩, step351032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170928 : Forces 13 101 12 [1,2,0,11,0,9,8,7,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258599
  decide +kernel

theorem step170929 : Forces 13 101 12 [1,2,0,0,11,9,8,7,5,0,6,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step170930 : Forces 13 101 12 [1,2,0,0,0,9,8,7,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105277 : Forces 13 101 11 [1,2,0,0,0,9,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step170926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170927⟩, step170928⟩, step170929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54358 : Forces 13 101 10 [1,2,0,0,0,9,8,7,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105277
  decide +kernel

theorem step54359 : Forces 13 101 10 [1,2,0,0,0,0,8,7,5,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step24242 : Forces 13 101 9 [1,2,0,0,0,0,8,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step54354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54355⟩, step54356⟩, step54357⟩, step54358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24243 : Forces 13 101 9 [1,2,0,0,0,0,0,7,5,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10987 : Forces 13 101 8 [1,2,0,0,0,0,0,7,5,0,6,4] [] Required := by
  refine splitGap ?_ step24237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24238⟩, step24239⟩, step24240⟩, step24241⟩, step24242⟩, True.intro⟩, True.intro⟩, step24243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10988 : Forces 13 101 8 [1,2,0,0,0,0,0,0,5,7,6,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step4347 : Forces 13 101 7 [1,2,0,0,0,0,0,0,0,5,0,4] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step4348 : Forces 13 101 7 [1,2,6,0,0,0,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(94,p 0x19316a32ca689e68a41852082902),(283,p 0x19316a32aa689e68a41852082902),(283,p 0x19316a2eaa689e58a41852082902),(283,p 0x19316a2e9a689e58841842082102),(95,p 0x19316a2e9a289a58841842082102),(471,p 0x19316a2a9a289a58841842082102),(95,p 0x19316a2a99e69a2108),(1981,p 0xb5ac9a279a294a)] ?_
  decide +kernel

theorem step10989 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step10990 : Forces 13 101 8 [1,2,7,6,0,0,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step24244 : Forces 13 101 9 [1,2,0,6,7,0,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step24245 : Forces 13 101 9 [1,2,8,6,7,0,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step24246 : Forces 13 101 9 [1,2,0,6,7,8,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(667,p 0x64c5a8cb2a92730839441c834618830c2),(333,p 0x64c5a8caa890730739439c824418820c2),(333,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step24247 : Forces 13 101 9 [1,2,0,6,7,0,8,0,0,5,0,4] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24248 : Forces 13 101 9 [1,2,0,6,7,0,0,8,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step24249 : Forces 13 101 9 [1,2,0,6,7,0,0,0,8,5,0,4] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step24250 : Forces 13 101 9 [1,2,0,6,7,0,0,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step10991 : Forces 13 101 8 [1,2,0,6,7,0,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24245⟩, True.intro⟩, True.intro⟩, step24246⟩, step24247⟩, step24248⟩, step24249⟩, True.intro⟩, step24250⟩, True.intro⟩
  decide +kernel

theorem step24251 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24252 : Forces 13 101 9 [1,2,8,6,0,7,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step54360 : Forces 13 101 10 [1,2,0,6,8,7,0,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step54361 : Forces 13 101 10 [1,2,9,6,8,7,0,0,0,5,0,4] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step54362 : Forces 13 101 10 [1,2,0,6,8,7,9,0,0,5,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step54363 : Forces 13 101 10 [1,2,0,6,8,7,0,9,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54364 : Forces 13 101 10 [1,2,0,6,8,7,0,0,9,5,0,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step54365 : Forces 13 101 10 [1,2,0,6,8,7,0,0,0,5,9,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step24253 : Forces 13 101 9 [1,2,0,6,8,7,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54362⟩, step54363⟩, step54364⟩, True.intro⟩, step54365⟩, True.intro⟩
  decide +kernel

theorem step54366 : Forces 13 101 10 [1,2,0,6,0,7,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54367 : Forces 13 101 10 [1,2,9,6,0,7,8,0,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step54368 : Forces 13 101 10 [1,2,0,6,9,7,8,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step105278 : Forces 13 101 11 [1,2,0,6,0,7,8,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105279 : Forces 13 101 11 [1,2,10,6,0,7,8,9,0,5,0,4] [] Required := by
  refine priced 9998 [(45,p 0x19316a3262502d2716931320a40e51862883142),(128,p 0x19316a3262502d2716931120a40c51862883142),(45,p 0x19316a32625029271493111ca40c51862883142),(21,p 0x19316a3262504472903146),(12,p 0xc98b5193128223148),(145,p 0xc98b51931281e3148),(160,p 0xc98b51929281e3148),(780,p 0xc98b51729281e3148),(20,p 0xc98b51725281e3148),(140,p 0x3262d42d291e3148),(206,p 0xc98b5094a4314a)] ?_
  decide +kernel

theorem step105280 : Forces 13 101 11 [1,2,0,6,10,7,8,9,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step105281 : Forces 13 101 11 [1,2,0,6,0,7,8,9,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105282 : Forces 13 101 11 [1,2,0,6,0,7,8,9,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54369 : Forces 13 101 10 [1,2,0,6,0,7,8,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105279⟩, True.intro⟩, step105280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105281⟩, True.intro⟩, step105282⟩, True.intro⟩
  decide +kernel

theorem step54370 : Forces 13 101 10 [1,2,0,6,0,7,8,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step105283 : Forces 13 101 11 [1,2,0,6,0,7,8,0,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105284 : Forces 13 101 11 [1,2,10,6,0,7,8,0,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170931 : Forces 13 101 12 [1,2,0,6,10,7,8,0,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step170932 : Forces 13 101 12 [1,2,11,6,10,7,8,0,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step258600 : Forces 13 101 13 [1,2,0,6,10,7,8,11,0,5,9,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step258601 : Forces 13 101 13 [1,2,12,6,10,7,8,11,0,5,9,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step258602 : Forces 13 101 13 [1,2,0,6,10,7,8,11,12,5,9,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step170933 : Forces 13 101 12 [1,2,0,6,10,7,8,11,0,5,9,4] [] Required := by
  refine splitGap ?_ step258600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170934 : Forces 13 101 12 [1,2,0,6,10,7,8,0,11,5,9,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step105285 : Forces 13 101 11 [1,2,0,6,10,7,8,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step170931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170933⟩, step170934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105286 : Forces 13 101 11 [1,2,0,6,0,7,8,10,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step105287 : Forces 13 101 11 [1,2,0,6,0,7,8,0,10,5,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54371 : Forces 13 101 10 [1,2,0,6,0,7,8,0,0,5,9,4] [] Required := by
  refine splitGap ?_ step105283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105284⟩, True.intro⟩, step105285⟩, True.intro⟩, True.intro⟩, step105286⟩, step105287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24254 : Forces 13 101 9 [1,2,0,6,0,7,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54367⟩, True.intro⟩, step54368⟩, True.intro⟩, True.intro⟩, step54369⟩, step54370⟩, True.intro⟩, step54371⟩, True.intro⟩
  decide +kernel

theorem step54372 : Forces 13 101 10 [1,2,0,6,0,7,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54373 : Forces 13 101 10 [1,2,9,6,0,7,0,8,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54374 : Forces 13 101 10 [1,2,0,6,9,7,0,8,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step105288 : Forces 13 101 11 [1,2,0,6,0,7,9,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105289 : Forces 13 101 11 [1,2,10,6,0,7,9,8,0,5,0,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step105290 : Forces 13 101 11 [1,2,0,6,10,7,9,8,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step105291 : Forces 13 101 11 [1,2,0,6,0,7,9,8,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step170935 : Forces 13 101 12 [1,2,0,6,0,7,9,8,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170936 : Forces 13 101 12 [1,2,11,6,0,7,9,8,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step170937 : Forces 13 101 12 [1,2,0,6,11,7,9,8,0,5,10,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step170938 : Forces 13 101 12 [1,2,0,6,0,7,9,8,11,5,10,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step105292 : Forces 13 101 11 [1,2,0,6,0,7,9,8,0,5,10,4] [] Required := by
  refine splitGap ?_ step170935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170936⟩, True.intro⟩, step170937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54375 : Forces 13 101 10 [1,2,0,6,0,7,9,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105289⟩, True.intro⟩, step105290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105291⟩, True.intro⟩, step105292⟩, True.intro⟩
  decide +kernel

theorem step54376 : Forces 13 101 10 [1,2,0,6,0,7,0,8,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105293 : Forces 13 101 11 [1,2,0,6,0,7,0,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105294 : Forces 13 101 11 [1,2,10,6,0,7,0,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105295 : Forces 13 101 11 [1,2,0,6,10,7,0,8,0,5,9,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step105296 : Forces 13 101 11 [1,2,0,6,0,7,10,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step105297 : Forces 13 101 11 [1,2,0,6,0,7,0,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step54377 : Forces 13 101 10 [1,2,0,6,0,7,0,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step105293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105294⟩, True.intro⟩, step105295⟩, True.intro⟩, step105296⟩, True.intro⟩, step105297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24255 : Forces 13 101 9 [1,2,0,6,0,7,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54373⟩, True.intro⟩, step54374⟩, True.intro⟩, step54375⟩, True.intro⟩, step54376⟩, True.intro⟩, step54377⟩, True.intro⟩
  decide +kernel

theorem step24256 : Forces 13 101 9 [1,2,0,6,0,7,0,0,8,5,0,4] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d265728e626414834618830c2),(278,p 0x64c5a862d255320e61e394824418820c2),(833,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step54378 : Forces 13 101 10 [1,2,0,6,0,7,0,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54379 : Forces 13 101 10 [1,2,9,6,0,7,0,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105298 : Forces 13 101 11 [1,2,0,6,9,7,0,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105299 : Forces 13 101 11 [1,2,10,6,9,7,0,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105300 : Forces 13 101 11 [1,2,0,6,9,7,10,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step170939 : Forces 13 101 12 [1,2,0,6,9,7,0,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step170940 : Forces 13 101 12 [1,2,11,6,9,7,0,10,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step404872 : Forces 13 101 15 [1,2,0,6,9,7,11,10,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404873 : Forces 13 101 15 [1,2,14,6,9,7,11,10,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404874 : Forces 13 101 15 [1,2,0,6,9,7,11,10,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351034 : Forces 13 101 14 [1,2,0,6,9,7,11,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step404872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258603 : Forces 13 101 13 [1,2,0,6,9,7,11,10,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351034
  decide +kernel

theorem step170941 : Forces 13 101 12 [1,2,0,6,9,7,11,10,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258603
  decide +kernel

theorem step170942 : Forces 13 101 12 [1,2,0,6,9,7,0,10,11,5,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105301 : Forces 13 101 11 [1,2,0,6,9,7,0,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step170939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170941⟩, True.intro⟩, step170942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105302 : Forces 13 101 11 [1,2,0,6,9,7,0,0,10,5,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54380 : Forces 13 101 10 [1,2,0,6,9,7,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105300⟩, step105301⟩, step105302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105303 : Forces 13 101 11 [1,2,0,6,0,7,9,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105304 : Forces 13 101 11 [1,2,10,6,0,7,9,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105305 : Forces 13 101 11 [1,2,0,6,10,7,9,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step170943 : Forces 13 101 12 [1,2,0,6,0,7,9,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170944 : Forces 13 101 12 [1,2,11,6,0,7,9,10,0,5,8,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step170945 : Forces 13 101 12 [1,2,0,6,11,7,9,10,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step170946 : Forces 13 101 12 [1,2,0,6,0,7,9,10,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105306 : Forces 13 101 11 [1,2,0,6,0,7,9,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step170943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170944⟩, True.intro⟩, step170945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105307 : Forces 13 101 11 [1,2,0,6,0,7,9,0,10,5,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54381 : Forces 13 101 10 [1,2,0,6,0,7,9,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105304⟩, True.intro⟩, step105305⟩, True.intro⟩, True.intro⟩, step105306⟩, step105307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105308 : Forces 13 101 11 [1,2,0,6,0,7,0,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105309 : Forces 13 101 11 [1,2,10,6,0,7,0,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105310 : Forces 13 101 11 [1,2,0,6,10,7,0,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step105311 : Forces 13 101 11 [1,2,0,6,0,7,10,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105312 : Forces 13 101 11 [1,2,0,6,0,7,0,9,10,5,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54382 : Forces 13 101 10 [1,2,0,6,0,7,0,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105309⟩, True.intro⟩, step105310⟩, True.intro⟩, step105311⟩, True.intro⟩, step105312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54383 : Forces 13 101 10 [1,2,0,6,0,7,0,0,9,5,8,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24257 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54379⟩, True.intro⟩, step54380⟩, True.intro⟩, step54381⟩, step54382⟩, step54383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10992 : Forces 13 101 8 [1,2,0,6,0,7,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24252⟩, True.intro⟩, step24253⟩, True.intro⟩, step24254⟩, step24255⟩, step24256⟩, True.intro⟩, step24257⟩, True.intro⟩
  decide +kernel

end Pure13L101
