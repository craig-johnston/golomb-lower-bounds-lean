import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42462 : Forces 13 101 9 [1,0,0,0,4,0,0,6,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step150015 : Forces 13 101 11 [1,8,0,0,4,0,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step228888 : Forces 13 101 12 [1,8,10,0,4,0,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step322556 : Forces 13 101 13 [1,8,10,11,4,0,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322557 : Forces 13 101 13 [1,8,10,11,4,12,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322558 : Forces 13 101 13 [1,8,10,11,4,0,12,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step322559 : Forces 13 101 13 [1,8,10,11,4,0,0,6,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228889 : Forces 13 101 12 [1,8,10,11,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322557⟩, step322558⟩, True.intro⟩, True.intro⟩, step322559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322560 : Forces 13 101 13 [1,8,10,0,4,11,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322561 : Forces 13 101 13 [1,8,10,12,4,11,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322562 : Forces 13 101 13 [1,8,10,0,4,11,12,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step322563 : Forces 13 101 13 [1,8,10,0,4,11,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228890 : Forces 13 101 12 [1,8,10,0,4,11,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322561⟩, True.intro⟩, True.intro⟩, step322562⟩, True.intro⟩, True.intro⟩, step322563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322564 : Forces 13 101 13 [1,8,10,0,4,0,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step425928 : Forces 13 101 15 [1,8,10,12,4,0,11,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425929 : Forces 13 101 15 [1,8,10,12,4,14,11,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step425930 : Forces 13 101 15 [1,8,10,12,4,0,11,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390013 : Forces 13 101 14 [1,8,10,12,4,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step425928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322565 : Forces 13 101 13 [1,8,10,12,4,0,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390013
  decide +kernel

theorem step425931 : Forces 13 101 15 [1,8,10,0,4,12,11,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425932 : Forces 13 101 15 [1,8,10,14,4,12,11,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step425933 : Forces 13 101 15 [1,8,10,0,4,12,11,6,7,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390014 : Forces 13 101 14 [1,8,10,0,4,12,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step425931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322566 : Forces 13 101 13 [1,8,10,0,4,12,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390014
  decide +kernel

theorem step322567 : Forces 13 101 13 [1,8,10,0,4,0,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228891 : Forces 13 101 12 [1,8,10,0,4,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322565⟩, True.intro⟩, step322566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228892 : Forces 13 101 12 [1,8,10,0,4,0,0,6,7,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step150016 : Forces 13 101 11 [1,8,10,0,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228889⟩, True.intro⟩, step228890⟩, step228891⟩, True.intro⟩, True.intro⟩, step228892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228893 : Forces 13 101 12 [1,8,0,10,4,0,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step228894 : Forces 13 101 12 [1,8,11,10,4,0,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step322568 : Forces 13 101 13 [1,8,0,10,4,11,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322569 : Forces 13 101 13 [1,8,12,10,4,11,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322570 : Forces 13 101 13 [1,8,0,10,4,11,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322571 : Forces 13 101 13 [1,8,0,10,4,11,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228895 : Forces 13 101 12 [1,8,0,10,4,11,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322570⟩, True.intro⟩, True.intro⟩, step322571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322572 : Forces 13 101 13 [1,8,0,10,4,0,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442104 : Forces 13 101 16 [1,8,12,10,4,0,11,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442105 : Forces 13 101 16 [1,8,12,10,4,15,11,6,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 26 ?_
  decide +kernel

theorem step442106 : Forces 13 101 16 [1,8,12,10,4,0,11,6,7,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step425934 : Forces 13 101 15 [1,8,12,10,4,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step442104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390015 : Forces 13 101 14 [1,8,12,10,4,0,11,6,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425934
  decide +kernel

theorem step322573 : Forces 13 101 13 [1,8,12,10,4,0,11,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390015
  decide +kernel

theorem step322574 : Forces 13 101 13 [1,8,0,10,4,12,11,6,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step322575 : Forces 13 101 13 [1,8,0,10,4,0,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228896 : Forces 13 101 12 [1,8,0,10,4,0,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322573⟩, True.intro⟩, True.intro⟩, step322574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228897 : Forces 13 101 12 [1,8,0,10,4,0,0,6,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150017 : Forces 13 101 11 [1,8,0,10,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228894⟩, True.intro⟩, True.intro⟩, step228895⟩, step228896⟩, True.intro⟩, True.intro⟩, step228897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228898 : Forces 13 101 12 [1,8,0,0,4,10,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322576 : Forces 13 101 13 [1,8,11,0,4,10,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322577 : Forces 13 101 13 [1,8,11,12,4,10,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step442107 : Forces 13 101 16 [1,8,11,0,4,10,12,6,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442108 : Forces 13 101 16 [1,8,11,15,4,10,12,6,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 35 ?_
  decide +kernel

theorem step442109 : Forces 13 101 16 [1,8,11,0,4,10,12,6,7,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step425935 : Forces 13 101 15 [1,8,11,0,4,10,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step442107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390016 : Forces 13 101 14 [1,8,11,0,4,10,12,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425935
  decide +kernel

theorem step322578 : Forces 13 101 13 [1,8,11,0,4,10,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390016
  decide +kernel

theorem step322579 : Forces 13 101 13 [1,8,11,0,4,10,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step228899 : Forces 13 101 12 [1,8,11,0,4,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322577⟩, True.intro⟩, True.intro⟩, step322578⟩, True.intro⟩, True.intro⟩, step322579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322580 : Forces 13 101 13 [1,8,0,11,4,10,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322581 : Forces 13 101 13 [1,8,12,11,4,10,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322582 : Forces 13 101 13 [1,8,0,11,4,10,12,6,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322583 : Forces 13 101 13 [1,8,0,11,4,10,0,6,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228900 : Forces 13 101 12 [1,8,0,11,4,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322582⟩, True.intro⟩, True.intro⟩, step322583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322584 : Forces 13 101 13 [1,8,0,0,4,10,11,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322585 : Forces 13 101 13 [1,8,12,0,4,10,11,6,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step322586 : Forces 13 101 13 [1,8,0,12,4,10,11,6,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step322587 : Forces 13 101 13 [1,8,0,0,4,10,11,6,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228901 : Forces 13 101 12 [1,8,0,0,4,10,11,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322585⟩, step322586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228902 : Forces 13 101 12 [1,8,0,0,4,10,0,6,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150018 : Forces 13 101 11 [1,8,0,0,4,10,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228899⟩, step228900⟩, True.intro⟩, True.intro⟩, step228901⟩, True.intro⟩, True.intro⟩, step228902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228903 : Forces 13 101 12 [1,8,0,0,4,0,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322588 : Forces 13 101 13 [1,8,11,0,4,0,10,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322589 : Forces 13 101 13 [1,8,11,12,4,0,10,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step322590 : Forces 13 101 13 [1,8,11,0,4,12,10,6,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322591 : Forces 13 101 13 [1,8,11,0,4,0,10,6,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step228904 : Forces 13 101 12 [1,8,11,0,4,0,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322589⟩, True.intro⟩, step322590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228905 : Forces 13 101 12 [1,8,0,11,4,0,10,6,7,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step228906 : Forces 13 101 12 [1,8,0,0,4,11,10,6,7,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step228907 : Forces 13 101 12 [1,8,0,0,4,0,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150019 : Forces 13 101 11 [1,8,0,0,4,0,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228904⟩, step228905⟩, True.intro⟩, step228906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150020 : Forces 13 101 11 [1,8,0,0,4,0,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step87897 : Forces 13 101 10 [1,8,0,0,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step150015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150016⟩, step150017⟩, True.intro⟩, step150018⟩, step150019⟩, True.intro⟩, True.intro⟩, step150020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42463 : Forces 13 101 9 [1,8,0,0,4,0,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87897
  decide +kernel

theorem step87898 : Forces 13 101 10 [1,0,8,0,4,0,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step228908 : Forces 13 101 12 [1,9,8,0,4,0,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228909 : Forces 13 101 12 [1,9,8,11,4,0,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c5209a6418a1cc40c61863083182),(833,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step322592 : Forces 13 101 13 [1,9,8,0,4,11,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322593 : Forces 13 101 13 [1,9,8,12,4,11,0,6,7,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step322594 : Forces 13 101 13 [1,9,8,0,4,11,12,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322595 : Forces 13 101 13 [1,9,8,0,4,11,0,6,7,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228910 : Forces 13 101 12 [1,9,8,0,4,11,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step322592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322593⟩, True.intro⟩, True.intro⟩, step322594⟩, True.intro⟩, True.intro⟩, step322595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228911 : Forces 13 101 12 [1,9,8,0,4,0,11,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228912 : Forces 13 101 12 [1,9,8,0,4,0,0,6,7,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150021 : Forces 13 101 11 [1,9,8,0,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228909⟩, True.intro⟩, step228910⟩, step228911⟩, True.intro⟩, True.intro⟩, step228912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87899 : Forces 13 101 10 [1,9,8,0,4,0,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150021
  decide +kernel

theorem step87900 : Forces 13 101 10 [1,0,8,9,4,0,0,6,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step87901 : Forces 13 101 10 [1,0,8,0,4,9,0,6,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step87902 : Forces 13 101 10 [1,0,8,0,4,0,9,6,7,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step87903 : Forces 13 101 10 [1,0,8,0,4,0,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42464 : Forces 13 101 9 [1,0,8,0,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step87898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87899⟩, True.intro⟩, step87900⟩, True.intro⟩, step87901⟩, step87902⟩, True.intro⟩, True.intro⟩, step87903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42465 : Forces 13 101 9 [1,0,0,8,4,0,0,6,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step87904 : Forces 13 101 10 [1,0,0,0,4,8,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step228913 : Forces 13 101 12 [1,9,0,0,4,8,0,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step425936 : Forces 13 101 15 [1,9,11,0,4,8,0,6,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step425937 : Forces 13 101 15 [1,9,11,14,4,8,0,6,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step425938 : Forces 13 101 15 [1,9,11,0,4,8,14,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425939 : Forces 13 101 15 [1,9,11,0,4,8,0,6,7,14,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step390017 : Forces 13 101 14 [1,9,11,0,4,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step425936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425937⟩, True.intro⟩, True.intro⟩, step425938⟩, True.intro⟩, True.intro⟩, step425939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322596 : Forces 13 101 13 [1,9,11,0,4,8,0,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step390017
  decide +kernel

theorem step228914 : Forces 13 101 12 [1,9,11,0,4,8,0,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322596
  decide +kernel

theorem step228915 : Forces 13 101 12 [1,9,0,11,4,8,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step228916 : Forces 13 101 12 [1,9,0,0,4,8,11,6,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step228917 : Forces 13 101 12 [1,9,0,0,4,8,0,6,7,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step150022 : Forces 13 101 11 [1,9,0,0,4,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step228913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228914⟩, step228915⟩, True.intro⟩, True.intro⟩, step228916⟩, True.intro⟩, True.intro⟩, step228917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87905 : Forces 13 101 10 [1,9,0,0,4,8,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150022
  decide +kernel

theorem step87906 : Forces 13 101 10 [1,0,9,0,4,8,0,6,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step87907 : Forces 13 101 10 [1,0,0,9,4,8,0,6,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step87908 : Forces 13 101 10 [1,0,0,0,4,8,9,6,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step87909 : Forces 13 101 10 [1,0,0,0,4,8,0,6,7,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42466 : Forces 13 101 9 [1,0,0,0,4,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step87904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87905⟩, step87906⟩, step87907⟩, True.intro⟩, True.intro⟩, step87908⟩, True.intro⟩, True.intro⟩, step87909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42467 : Forces 13 101 9 [1,0,0,0,4,0,8,6,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42468 : Forces 13 101 9 [1,0,0,0,4,0,0,6,7,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19169 : Forces 13 101 8 [1,0,0,0,4,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step42462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42463⟩, step42464⟩, step42465⟩, True.intro⟩, step42466⟩, step42467⟩, True.intro⟩, True.intro⟩, step42468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42469 : Forces 13 101 9 [1,0,0,0,4,0,0,6,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step228918 : Forces 13 101 12 [1,8,0,0,4,0,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step390018 : Forces 13 101 14 [1,8,11,0,4,0,0,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step390019 : Forces 13 101 14 [1,8,11,13,4,0,0,6,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0xc9894134483143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step425940 : Forces 13 101 15 [1,8,11,0,4,13,0,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442110 : Forces 13 101 16 [1,8,11,14,4,13,0,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442111 : Forces 13 101 16 [1,8,11,14,4,13,15,6,0,7,3,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step442112 : Forces 13 101 16 [1,8,11,14,4,13,0,6,15,7,3,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step425941 : Forces 13 101 15 [1,8,11,14,4,13,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442111⟩, True.intro⟩, step442112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425942 : Forces 13 101 15 [1,8,11,0,4,13,14,6,0,7,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step425943 : Forces 13 101 15 [1,8,11,0,4,13,0,6,14,7,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390020 : Forces 13 101 14 [1,8,11,0,4,13,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step425940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425941⟩, True.intro⟩, True.intro⟩, step425942⟩, True.intro⟩, step425943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390021 : Forces 13 101 14 [1,8,11,0,4,0,13,6,0,7,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step390022 : Forces 13 101 14 [1,8,11,0,4,0,0,6,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step322597 : Forces 13 101 13 [1,8,11,0,4,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step390018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390019⟩, True.intro⟩, step390020⟩, step390021⟩, True.intro⟩, step390022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228919 : Forces 13 101 12 [1,8,11,0,4,0,0,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step322597
  decide +kernel

theorem step228920 : Forces 13 101 12 [1,8,0,11,4,0,0,6,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step228921 : Forces 13 101 12 [1,8,0,0,4,11,0,6,0,7,3,2] [] Required := by
  refine priced 2 [(1,p 0x4a521ce71618c6),(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step390023 : Forces 13 101 14 [1,8,0,0,4,0,11,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step425944 : Forces 13 101 15 [1,8,13,0,4,0,11,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442113 : Forces 13 101 16 [1,8,13,14,4,0,11,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442114 : Forces 13 101 16 [1,8,13,14,4,15,11,6,0,7,3,2] [] Required := by
  refine collision 0 4 4 8 36 ?_
  decide +kernel

theorem step442115 : Forces 13 101 16 [1,8,13,14,4,0,11,6,15,7,3,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step425945 : Forces 13 101 15 [1,8,13,14,4,0,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442114⟩, True.intro⟩, True.intro⟩, step442115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442116 : Forces 13 101 16 [1,8,13,0,4,14,11,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448603 : Forces 13 101 17 [1,8,13,15,4,14,11,6,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448604 : Forces 13 101 17 [1,8,13,15,4,14,11,6,16,7,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442117 : Forces 13 101 16 [1,8,13,15,4,14,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step448603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442118 : Forces 13 101 16 [1,8,13,0,4,14,11,6,15,7,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step425946 : Forces 13 101 15 [1,8,13,0,4,14,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step442116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425947 : Forces 13 101 15 [1,8,13,0,4,0,11,6,14,7,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step390024 : Forces 13 101 14 [1,8,13,0,4,0,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step425944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425945⟩, True.intro⟩, step425946⟩, True.intro⟩, True.intro⟩, step425947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390025 : Forces 13 101 14 [1,8,0,13,4,0,11,6,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step390026 : Forces 13 101 14 [1,8,0,0,4,13,11,6,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step390027 : Forces 13 101 14 [1,8,0,0,4,0,11,6,13,7,3,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step322598 : Forces 13 101 13 [1,8,0,0,4,0,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step390023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390024⟩, step390025⟩, True.intro⟩, step390026⟩, True.intro⟩, True.intro⟩, step390027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228922 : Forces 13 101 12 [1,8,0,0,4,0,11,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step322598
  decide +kernel

theorem step228923 : Forces 13 101 12 [1,8,0,0,4,0,0,6,11,7,3,2] [] Required := by
  refine priced 9999 [(588,p 0x2a890628f2c518820c2),(588,p 0x2288e628d24418820c2),(589,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step150023 : Forces 13 101 11 [1,8,0,0,4,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step228918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228919⟩, step228920⟩, True.intro⟩, step228921⟩, step228922⟩, True.intro⟩, step228923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87910 : Forces 13 101 10 [1,8,0,0,4,0,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150023
  decide +kernel

theorem step42470 : Forces 13 101 9 [1,8,0,0,4,0,0,6,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step87910
  decide +kernel

theorem step87911 : Forces 13 101 10 [1,0,8,0,4,0,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step87912 : Forces 13 101 10 [1,9,8,0,4,0,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87913 : Forces 13 101 10 [1,0,8,9,4,0,0,6,0,7,3,2] [] Required := by
  refine priced 9 [(1,p 0xc989413448314398818c3162882)] ?_
  decide +kernel

theorem step228924 : Forces 13 101 12 [1,0,8,0,4,9,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step228925 : Forces 13 101 12 [1,11,8,0,4,9,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228926 : Forces 13 101 12 [1,0,8,11,4,9,0,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step425948 : Forces 13 101 15 [1,0,8,0,4,9,11,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step448605 : Forces 13 101 17 [1,14,8,0,4,9,11,6,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448606 : Forces 13 101 17 [1,14,8,16,4,9,11,6,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step448607 : Forces 13 101 17 [1,14,8,0,4,9,11,6,16,7,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step442119 : Forces 13 101 16 [1,14,8,0,4,9,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step448605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425949 : Forces 13 101 15 [1,14,8,0,4,9,11,6,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step442119
  decide +kernel

theorem step425950 : Forces 13 101 15 [1,0,8,14,4,9,11,6,0,7,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step425951 : Forces 13 101 15 [1,0,8,0,4,9,11,6,14,7,3,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step390028 : Forces 13 101 14 [1,0,8,0,4,9,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step425948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step425949⟩, True.intro⟩, step425950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322599 : Forces 13 101 13 [1,0,8,0,4,9,11,6,0,7,3,2] [] Required := by
  refine advance 4 6 ?_ step390028
  decide +kernel

theorem step228927 : Forces 13 101 12 [1,0,8,0,4,9,11,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step322599
  decide +kernel

theorem step228928 : Forces 13 101 12 [1,0,8,0,4,9,0,6,11,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150024 : Forces 13 101 11 [1,0,8,0,4,9,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step228924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228925⟩, True.intro⟩, step228926⟩, True.intro⟩, True.intro⟩, step228927⟩, True.intro⟩, step228928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87914 : Forces 13 101 10 [1,0,8,0,4,9,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150024
  decide +kernel

theorem step228929 : Forces 13 101 12 [1,0,8,0,4,0,9,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228930 : Forces 13 101 12 [1,11,8,0,4,0,9,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228931 : Forces 13 101 12 [1,0,8,11,4,0,9,6,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228932 : Forces 13 101 12 [1,0,8,0,4,11,9,6,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step228933 : Forces 13 101 12 [1,0,8,0,4,0,9,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step150025 : Forces 13 101 11 [1,0,8,0,4,0,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step228929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228930⟩, True.intro⟩, step228931⟩, True.intro⟩, step228932⟩, True.intro⟩, True.intro⟩, step228933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87915 : Forces 13 101 10 [1,0,8,0,4,0,9,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150025
  decide +kernel

theorem step87916 : Forces 13 101 10 [1,0,8,0,4,0,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42471 : Forces 13 101 9 [1,0,8,0,4,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step87911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87912⟩, True.intro⟩, step87913⟩, True.intro⟩, step87914⟩, step87915⟩, True.intro⟩, step87916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42472 : Forces 13 101 9 [1,0,0,8,4,0,0,6,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step42473 : Forces 13 101 9 [1,0,0,0,4,8,0,6,0,7,3,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step87917 : Forces 13 101 10 [1,0,0,0,4,0,8,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step87918 : Forces 13 101 10 [1,9,0,0,4,0,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step228934 : Forces 13 101 12 [1,0,9,0,4,0,8,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step228935 : Forces 13 101 12 [1,11,9,0,4,0,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step228936 : Forces 13 101 12 [1,0,9,11,4,0,8,6,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step228937 : Forces 13 101 12 [1,0,9,0,4,11,8,6,0,7,3,2] [] Required := by
  refine priced 9998 [(333,p 0x64c4a0624e25261292911c83162882),(667,p 0x192d2812938d14830e1882),(2333,p 0x10840a1082)] ?_
  decide +kernel

theorem step228938 : Forces 13 101 12 [1,0,9,0,4,0,8,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step150026 : Forces 13 101 11 [1,0,9,0,4,0,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step228934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228935⟩, True.intro⟩, step228936⟩, True.intro⟩, step228937⟩, True.intro⟩, True.intro⟩, step228938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87919 : Forces 13 101 10 [1,0,9,0,4,0,8,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step150026
  decide +kernel

theorem step87920 : Forces 13 101 10 [1,0,0,9,4,0,8,6,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062873106962882),(834,p 0x34631438a1082),(833,p 0x631838a1082)] ?_
  decide +kernel

theorem step87921 : Forces 13 101 10 [1,0,0,0,4,9,8,6,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e2d26226922082),(1,p 0x25291238a1082),(4,p 0x1238a1082)] ?_
  decide +kernel

theorem step87922 : Forces 13 101 10 [1,0,0,0,4,0,8,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step42474 : Forces 13 101 9 [1,0,0,0,4,0,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step87917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87918⟩, step87919⟩, step87920⟩, True.intro⟩, step87921⟩, True.intro⟩, True.intro⟩, step87922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42475 : Forces 13 101 9 [1,0,0,0,4,0,0,6,8,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step19170 : Forces 13 101 8 [1,0,0,0,4,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step42469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42470⟩, step42471⟩, step42472⟩, True.intro⟩, step42473⟩, step42474⟩, True.intro⟩, step42475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19171 : Forces 13 101 8 [1,0,0,0,4,0,0,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
