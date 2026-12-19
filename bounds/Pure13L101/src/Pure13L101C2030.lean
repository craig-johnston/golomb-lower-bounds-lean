import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20561 : Forces 13 101 8 [4,1,0,3,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step20562 : Forces 13 101 8 [4,1,7,3,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step20563 : Forces 13 101 8 [4,1,0,3,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step20564 : Forces 13 101 8 [4,1,0,3,0,6,7,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step20565 : Forces 13 101 8 [4,1,0,3,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 80 [(1,p 0xcb2c98941728e622414834618828c2),(3,p 0xcb2c98941524e622414834618828c2),(4,p 0xcb2c94941320e61e314824418820c2),(2,p 0xcb2a92941120e61a314824418820c2),(2,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20566 : Forces 13 101 8 [4,1,0,3,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step20567 : Forces 13 101 8 [4,1,0,3,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(370,p 0xc98b51965524e622414834618828c2),(371,p 0xc98b51955320e61e394824418820c2),(494,p 0xc98b51955120e61e314824418820c2),(123,p 0xc98b5154d120e61a314824418820c2),(370,p 0x316b2239ce)] ?_
  decide +kernel

theorem step47239 : Forces 13 101 9 [4,1,0,3,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47240 : Forces 13 101 9 [4,1,8,3,0,6,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47241 : Forces 13 101 9 [4,1,0,3,8,6,0,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2a92730839441c834618830c2),(1,p 0x32caa890730739439c82c518820c2),(3,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step162786 : Forces 13 101 11 [4,1,0,3,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162787 : Forces 13 101 11 [4,1,10,3,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 14 ?_
  decide +kernel

theorem step162788 : Forces 13 101 11 [4,1,0,3,10,6,8,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step249249 : Forces 13 101 12 [4,1,0,3,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249250 : Forces 13 101 12 [4,1,11,3,0,6,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step249251 : Forces 13 101 12 [4,1,0,3,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step249252 : Forces 13 101 12 [4,1,0,3,0,6,8,10,11,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229481e39482c518820c2),(715,p 0x32629229481e394824418820c2)] ?_
  decide +kernel

theorem step249253 : Forces 13 101 12 [4,1,0,3,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step162789 : Forces 13 101 11 [4,1,0,3,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step249249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249250⟩, True.intro⟩, step249251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249252⟩, step249253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162790 : Forces 13 101 11 [4,1,0,3,0,6,8,0,10,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step162791 : Forces 13 101 11 [4,1,0,3,0,6,8,0,0,10,7,2] [] Required := by
  refine priced 10002 [(1250,p 0xcaa4a0e21061e394824418820c2),(417,p 0xaa6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step97102 : Forces 13 101 10 [4,1,0,3,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step162786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162787⟩, True.intro⟩, step162788⟩, True.intro⟩, True.intro⟩, step162789⟩, step162790⟩, step162791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47242 : Forces 13 101 9 [4,1,0,3,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97102
  decide +kernel

theorem step162792 : Forces 13 101 11 [4,1,0,3,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162793 : Forces 13 101 11 [4,1,10,3,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step162794 : Forces 13 101 11 [4,1,0,3,10,6,0,8,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step249254 : Forces 13 101 12 [4,1,0,3,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249255 : Forces 13 101 12 [4,1,11,3,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249256 : Forces 13 101 12 [4,1,0,3,11,6,10,8,0,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step346442 : Forces 13 101 13 [4,1,0,3,0,6,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346443 : Forces 13 101 13 [4,1,12,3,0,6,10,8,11,0,7,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step346444 : Forces 13 101 13 [4,1,0,3,12,6,10,8,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step346445 : Forces 13 101 13 [4,1,0,3,0,6,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step249257 : Forces 13 101 12 [4,1,0,3,0,6,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step346442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346443⟩, True.intro⟩, step346444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249258 : Forces 13 101 12 [4,1,0,3,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step162795 : Forces 13 101 11 [4,1,0,3,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step249254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249255⟩, True.intro⟩, step249256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249257⟩, step249258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249259 : Forces 13 101 12 [4,1,0,3,0,6,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249260 : Forces 13 101 12 [4,1,11,3,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step249261 : Forces 13 101 12 [4,1,0,3,11,6,0,8,10,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step346446 : Forces 13 101 13 [4,1,0,3,0,6,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346447 : Forces 13 101 13 [4,1,12,3,0,6,11,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step346448 : Forces 13 101 13 [4,1,0,3,12,6,11,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step346449 : Forces 13 101 13 [4,1,0,3,0,6,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step249262 : Forces 13 101 12 [4,1,0,3,0,6,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step346446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346447⟩, True.intro⟩, step346448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249263 : Forces 13 101 12 [4,1,0,3,0,6,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step162796 : Forces 13 101 11 [4,1,0,3,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step249259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249260⟩, True.intro⟩, step249261⟩, True.intro⟩, step249262⟩, True.intro⟩, True.intro⟩, step249263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249264 : Forces 13 101 12 [4,1,0,3,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249265 : Forces 13 101 12 [4,1,11,3,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step249266 : Forces 13 101 12 [4,1,0,3,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249267 : Forces 13 101 12 [4,1,0,3,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249268 : Forces 13 101 12 [4,1,0,3,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162797 : Forces 13 101 11 [4,1,0,3,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step249264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249265⟩, True.intro⟩, step249266⟩, True.intro⟩, step249267⟩, True.intro⟩, step249268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97103 : Forces 13 101 10 [4,1,0,3,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step162792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162793⟩, True.intro⟩, step162794⟩, True.intro⟩, step162795⟩, True.intro⟩, step162796⟩, step162797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47243 : Forces 13 101 9 [4,1,0,3,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97103
  decide +kernel

theorem step47244 : Forces 13 101 9 [4,1,0,3,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 9998 [(370,p 0x32629265524e622414834618830c2),(186,p 0x32629255324e61e394824418820c2),(555,p 0x32629255320e61e314824418820c2),(185,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step162798 : Forces 13 101 11 [4,1,0,3,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162799 : Forces 13 101 11 [4,1,10,3,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162800 : Forces 13 101 11 [4,1,0,3,10,6,0,0,0,8,7,2] [] Required := by
  refine priced 12 [(1,p 0xcb2a92730839441c834618830c2)] ?_
  decide +kernel

theorem step162801 : Forces 13 101 11 [4,1,0,3,0,6,10,0,0,8,7,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e394824418820c2),(834,p 0xca6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step249269 : Forces 13 101 12 [4,1,0,3,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249270 : Forces 13 101 12 [4,1,11,3,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249271 : Forces 13 101 12 [4,1,0,3,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step249272 : Forces 13 101 12 [4,1,0,3,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step249273 : Forces 13 101 12 [4,1,0,3,0,6,0,10,11,8,7,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162802 : Forces 13 101 11 [4,1,0,3,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step249269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249270⟩, True.intro⟩, step249271⟩, True.intro⟩, step249272⟩, True.intro⟩, step249273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162803 : Forces 13 101 11 [4,1,0,3,0,6,0,0,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x55120e61e394824418820c2)] ?_
  decide +kernel

theorem step97104 : Forces 13 101 10 [4,1,0,3,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162799⟩, True.intro⟩, step162800⟩, True.intro⟩, step162801⟩, step162802⟩, step162803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47245 : Forces 13 101 9 [4,1,0,3,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97104
  decide +kernel

theorem step20568 : Forces 13 101 8 [4,1,0,3,0,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47240⟩, True.intro⟩, step47241⟩, True.intro⟩, step47242⟩, step47243⟩, step47244⟩, step47245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9223 : Forces 13 101 7 [4,1,0,3,0,6,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20562⟩, True.intro⟩, step20563⟩, True.intro⟩, step20564⟩, step20565⟩, step20566⟩, step20567⟩, step20568⟩, True.intro⟩
  decide +kernel

theorem step20569 : Forces 13 101 8 [4,1,0,3,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step20570 : Forces 13 101 8 [4,1,7,3,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step20571 : Forces 13 101 8 [4,1,0,3,7,0,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step20572 : Forces 13 101 8 [4,1,0,3,0,7,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step20573 : Forces 13 101 8 [4,1,0,3,0,0,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0xcb2c98940a49c9a241482c518828c2),(513,p 0x6595494a089a294824418820c2),(256,p 0x64a528318c)] ?_
  decide +kernel

theorem step20574 : Forces 13 101 8 [4,1,0,3,0,0,6,0,7,0,0,2] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step47246 : Forces 13 101 9 [4,1,0,3,0,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47247 : Forces 13 101 9 [4,1,8,3,0,0,6,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step47248 : Forces 13 101 9 [4,1,0,3,8,0,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47249 : Forces 13 101 9 [4,1,0,3,0,8,6,0,0,7,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step47250 : Forces 13 101 9 [4,1,0,3,0,0,6,8,0,7,0,2] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47251 : Forces 13 101 9 [4,1,0,3,0,0,6,0,8,7,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97105 : Forces 13 101 10 [4,1,0,3,0,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97106 : Forces 13 101 10 [4,1,9,3,0,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97107 : Forces 13 101 10 [4,1,0,3,9,0,6,0,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step97108 : Forces 13 101 10 [4,1,0,3,0,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step97109 : Forces 13 101 10 [4,1,0,3,0,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97110 : Forces 13 101 10 [4,1,0,3,0,0,6,0,9,7,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step47252 : Forces 13 101 9 [4,1,0,3,0,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step97105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97106⟩, True.intro⟩, step97107⟩, step97108⟩, True.intro⟩, step97109⟩, step97110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20575 : Forces 13 101 8 [4,1,0,3,0,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step47246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47247⟩, True.intro⟩, step47248⟩, step47249⟩, True.intro⟩, step47250⟩, step47251⟩, True.intro⟩, step47252⟩, True.intro⟩
  decide +kernel

theorem step47253 : Forces 13 101 9 [4,1,0,3,0,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47254 : Forces 13 101 9 [4,1,8,3,0,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47255 : Forces 13 101 9 [4,1,0,3,8,0,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x32cb24a0e4c831439882c518828c2),(741,p 0x32cae4a0e44831439882c518828c2),(370,p 0x174c8420318c)] ?_
  decide +kernel

theorem step162804 : Forces 13 101 11 [4,1,0,3,0,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162805 : Forces 13 101 11 [4,1,10,3,0,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 4 5 7 14 ?_
  decide +kernel

theorem step162806 : Forces 13 101 11 [4,1,0,3,10,8,6,0,0,0,7,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a2c518820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step249274 : Forces 13 101 12 [4,1,0,3,0,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249275 : Forces 13 101 12 [4,1,11,3,0,8,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249276 : Forces 13 101 12 [4,1,0,3,11,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step249277 : Forces 13 101 12 [4,1,0,3,0,8,6,10,11,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229481e39482c518820c2),(715,p 0x32629229481e394824418820c2)] ?_
  decide +kernel

theorem step346450 : Forces 13 101 13 [4,1,0,3,0,8,6,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346451 : Forces 13 101 13 [4,1,12,3,0,8,6,10,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step346452 : Forces 13 101 13 [4,1,0,3,12,8,6,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346453 : Forces 13 101 13 [4,1,0,3,0,8,6,10,12,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step249278 : Forces 13 101 12 [4,1,0,3,0,8,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step346450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346451⟩, True.intro⟩, step346452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162807 : Forces 13 101 11 [4,1,0,3,0,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step249274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249275⟩, True.intro⟩, step249276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249277⟩, step249278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162808 : Forces 13 101 11 [4,1,0,3,0,8,6,0,10,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step162809 : Forces 13 101 11 [4,1,0,3,0,8,6,0,0,10,7,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step97111 : Forces 13 101 10 [4,1,0,3,0,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step162804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162805⟩, True.intro⟩, step162806⟩, True.intro⟩, True.intro⟩, step162807⟩, step162808⟩, step162809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47256 : Forces 13 101 9 [4,1,0,3,0,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97111
  decide +kernel

theorem step162810 : Forces 13 101 11 [4,1,0,3,0,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step162811 : Forces 13 101 11 [4,1,10,3,0,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 14 ?_
  decide +kernel

theorem step162812 : Forces 13 101 11 [4,1,0,3,10,0,6,8,0,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step249279 : Forces 13 101 12 [4,1,0,3,0,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step249280 : Forces 13 101 12 [4,1,11,3,0,10,6,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step249281 : Forces 13 101 12 [4,1,0,3,11,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249282 : Forces 13 101 12 [4,1,0,3,0,10,6,8,11,0,7,2] [] Required := by
  refine priced 9999 [(385,p 0x64c524629029472241482c518828c2),(384,p 0x64c524629029472239482c518820c2),(577,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step346454 : Forces 13 101 13 [4,1,0,3,0,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step346455 : Forces 13 101 13 [4,1,12,3,0,10,6,8,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step346456 : Forces 13 101 13 [4,1,0,3,12,10,6,8,0,11,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step346457 : Forces 13 101 13 [4,1,0,3,0,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step249283 : Forces 13 101 12 [4,1,0,3,0,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step346454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346455⟩, True.intro⟩, step346456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162813 : Forces 13 101 11 [4,1,0,3,0,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step249279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249280⟩, True.intro⟩, step249281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249282⟩, step249283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162814 : Forces 13 101 11 [4,1,0,3,0,0,6,8,10,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step249284 : Forces 13 101 12 [4,1,0,3,0,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249285 : Forces 13 101 12 [4,1,11,3,0,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step249286 : Forces 13 101 12 [4,1,0,3,11,0,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249287 : Forces 13 101 12 [4,1,0,3,0,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249288 : Forces 13 101 12 [4,1,0,3,0,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162815 : Forces 13 101 11 [4,1,0,3,0,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step249284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249285⟩, True.intro⟩, step249286⟩, step249287⟩, True.intro⟩, True.intro⟩, step249288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97112 : Forces 13 101 10 [4,1,0,3,0,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step162810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162811⟩, True.intro⟩, step162812⟩, step162813⟩, True.intro⟩, True.intro⟩, step162814⟩, step162815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47257 : Forces 13 101 9 [4,1,0,3,0,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97112
  decide +kernel

theorem step47258 : Forces 13 101 9 [4,1,0,3,0,0,6,0,8,0,7,2] [] Required := by
  refine priced 10001 [(417,p 0x32629264a41c99e39482c518820c2),(833,p 0x32629254941c99e39482c518820c2)] ?_
  decide +kernel

theorem step162816 : Forces 13 101 11 [4,1,0,3,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step162817 : Forces 13 101 11 [4,1,10,3,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162818 : Forces 13 101 11 [4,1,0,3,10,0,6,0,0,8,7,2] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step249289 : Forces 13 101 12 [4,1,0,3,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step249290 : Forces 13 101 12 [4,1,11,3,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249291 : Forces 13 101 12 [4,1,0,3,11,10,6,0,0,8,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1954941c420c2c518820c2),(715,p 0x1954941c420c24418820c2)] ?_
  decide +kernel

theorem step249292 : Forces 13 101 12 [4,1,0,3,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step249293 : Forces 13 101 12 [4,1,0,3,0,10,6,0,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step162819 : Forces 13 101 11 [4,1,0,3,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step249289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249290⟩, True.intro⟩, step249291⟩, True.intro⟩, True.intro⟩, step249292⟩, step249293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249294 : Forces 13 101 12 [4,1,0,3,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step249295 : Forces 13 101 12 [4,1,11,3,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step249296 : Forces 13 101 12 [4,1,0,3,11,0,6,10,0,8,7,2] [] Required := by
  refine priced 25 [(1,p 0x64c4a0524e4c831441882c518828c2),(2,p 0x64a4a04a4e44731439882c518820c2)] ?_
  decide +kernel

theorem step249297 : Forces 13 101 12 [4,1,0,3,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step249298 : Forces 13 101 12 [4,1,0,3,0,0,6,10,11,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x9a239482c518828c2),(417,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step162820 : Forces 13 101 11 [4,1,0,3,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step249294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249295⟩, True.intro⟩, step249296⟩, step249297⟩, True.intro⟩, True.intro⟩, step249298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162821 : Forces 13 101 11 [4,1,0,3,0,0,6,0,10,8,7,2] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97113 : Forces 13 101 10 [4,1,0,3,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162817⟩, True.intro⟩, step162818⟩, step162819⟩, True.intro⟩, step162820⟩, step162821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47259 : Forces 13 101 9 [4,1,0,3,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97113
  decide +kernel

theorem step20576 : Forces 13 101 8 [4,1,0,3,0,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47254⟩, True.intro⟩, step47255⟩, step47256⟩, True.intro⟩, step47257⟩, step47258⟩, step47259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9224 : Forces 13 101 7 [4,1,0,3,0,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20570⟩, True.intro⟩, step20571⟩, step20572⟩, True.intro⟩, step20573⟩, step20574⟩, step20575⟩, step20576⟩, True.intro⟩
  decide +kernel

end Pure13L101
