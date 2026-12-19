import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26505 : Forces 13 101 9 [1,4,0,0,0,2,0,6,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57923 : Forces 13 101 10 [1,4,8,0,0,2,0,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step57924 : Forces 13 101 10 [1,4,8,9,0,2,0,6,0,0,7,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step57925 : Forces 13 101 10 [1,4,8,0,9,2,0,6,0,0,7,3] [] Required := by
  refine priced 10000 [(625,p 0x1964c4a0992730839468c41862083102),(937,p 0x2e4a523c73982108),(1563,p 0x2a4a523c73982108),(937,p 0x2a4a52)] ?_
  decide +kernel

theorem step57926 : Forces 13 101 10 [1,4,8,0,0,2,9,6,0,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x1525291a2108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step177071 : Forces 13 101 12 [1,4,8,0,0,2,0,6,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406831 : Forces 13 101 15 [1,4,8,11,0,2,0,6,9,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step406832 : Forces 13 101 15 [1,4,8,11,14,2,0,6,9,0,7,3] [] Required := by
  refine priced 10001 [(335,p 0xc98a48c520992730839441c8),(439,p 0x64c52462904c939841ca),(105,p 0x64c524629044839841ca),(167,p 0x1929492241cc),(460,p 0x314a2241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step406833 : Forces 13 101 15 [1,4,8,11,0,2,14,6,9,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32629229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step406834 : Forces 13 101 15 [1,4,8,11,0,2,0,6,9,14,7,3] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step354943 : Forces 13 101 14 [1,4,8,11,0,2,0,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step406831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406832⟩, True.intro⟩, step406833⟩, True.intro⟩, True.intro⟩, step406834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265004 : Forces 13 101 13 [1,4,8,11,0,2,0,6,9,0,7,3] [] Required := by
  refine advance 0 3 ?_ step354943
  decide +kernel

theorem step177072 : Forces 13 101 12 [1,4,8,11,0,2,0,6,9,0,7,3] [] Required := by
  refine advance 1 3 ?_ step265004
  decide +kernel

theorem step177073 : Forces 13 101 12 [1,4,8,0,11,2,0,6,9,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177074 : Forces 13 101 12 [1,4,8,0,0,2,11,6,9,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step177075 : Forces 13 101 12 [1,4,8,0,0,2,0,6,9,11,7,3] [] Required := by
  refine priced 10003 [(1429,p 0x1324e61e68841842082102),(1428,p 0x1a2108)] ?_
  decide +kernel

theorem step110187 : Forces 13 101 11 [1,4,8,0,0,2,0,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step177071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177072⟩, step177073⟩, True.intro⟩, step177074⟩, True.intro⟩, True.intro⟩, step177075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57927 : Forces 13 101 10 [1,4,8,0,0,2,0,6,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110187
  decide +kernel

theorem step177076 : Forces 13 101 12 [1,4,8,0,0,2,0,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step177077 : Forces 13 101 12 [1,4,8,11,0,2,0,6,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177078 : Forces 13 101 12 [1,4,8,0,11,2,0,6,0,9,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177079 : Forces 13 101 12 [1,4,8,0,0,2,11,6,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177080 : Forces 13 101 12 [1,4,8,0,0,2,0,6,11,9,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110188 : Forces 13 101 11 [1,4,8,0,0,2,0,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step177076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177077⟩, step177078⟩, True.intro⟩, step177079⟩, True.intro⟩, step177080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57928 : Forces 13 101 10 [1,4,8,0,0,2,0,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110188
  decide +kernel

theorem step26506 : Forces 13 101 9 [1,4,8,0,0,2,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step57923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57924⟩, step57925⟩, True.intro⟩, step57926⟩, True.intro⟩, step57927⟩, step57928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57929 : Forces 13 101 10 [1,4,0,8,0,2,0,6,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57930 : Forces 13 101 10 [1,4,9,8,0,2,0,6,0,0,7,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step57931 : Forces 13 101 10 [1,4,0,8,9,2,0,6,0,0,7,3] [] Required := by
  refine priced 51 [(3,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0992730839439c834618830c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step265005 : Forces 13 101 13 [1,4,0,8,0,2,9,6,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step265006 : Forces 13 101 13 [1,4,12,8,0,2,9,6,0,0,7,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step265007 : Forces 13 101 13 [1,4,0,8,12,2,9,6,0,0,7,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step265008 : Forces 13 101 13 [1,4,0,8,0,2,9,6,12,0,7,3] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step354944 : Forces 13 101 14 [1,4,0,8,0,2,9,6,0,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354945 : Forces 13 101 14 [1,4,13,8,0,2,9,6,0,12,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step354946 : Forces 13 101 14 [1,4,0,8,13,2,9,6,0,12,7,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step354947 : Forces 13 101 14 [1,4,0,8,0,2,9,6,13,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step265009 : Forces 13 101 13 [1,4,0,8,0,2,9,6,0,12,7,3] [] Required := by
  refine splitGap ?_ step354944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354945⟩, True.intro⟩, step354946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177081 : Forces 13 101 12 [1,4,0,8,0,2,9,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step265005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265006⟩, True.intro⟩, step265007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265008⟩, step265009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110189 : Forces 13 101 11 [1,4,0,8,0,2,9,6,0,0,7,3] [] Required := by
  refine advance 5 7 ?_ step177081
  decide +kernel

theorem step57932 : Forces 13 101 10 [1,4,0,8,0,2,9,6,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110189
  decide +kernel

theorem step177082 : Forces 13 101 12 [1,4,0,8,0,2,0,6,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177083 : Forces 13 101 12 [1,4,11,8,0,2,0,6,9,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177084 : Forces 13 101 12 [1,4,0,8,11,2,0,6,9,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step177085 : Forces 13 101 12 [1,4,0,8,0,2,11,6,9,0,7,3] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step265010 : Forces 13 101 13 [1,4,0,8,0,2,0,6,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265011 : Forces 13 101 13 [1,4,12,8,0,2,0,6,9,11,7,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step265012 : Forces 13 101 13 [1,4,0,8,12,2,0,6,9,11,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step265013 : Forces 13 101 13 [1,4,0,8,0,2,12,6,9,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step177086 : Forces 13 101 12 [1,4,0,8,0,2,0,6,9,11,7,3] [] Required := by
  refine splitGap ?_ step265010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265011⟩, True.intro⟩, step265012⟩, True.intro⟩, step265013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110190 : Forces 13 101 11 [1,4,0,8,0,2,0,6,9,0,7,3] [] Required := by
  refine splitGap ?_ step177082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177083⟩, True.intro⟩, step177084⟩, True.intro⟩, step177085⟩, True.intro⟩, True.intro⟩, step177086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57933 : Forces 13 101 10 [1,4,0,8,0,2,0,6,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110190
  decide +kernel

theorem step177087 : Forces 13 101 12 [1,4,0,8,0,2,0,6,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177088 : Forces 13 101 12 [1,4,11,8,0,2,0,6,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177089 : Forces 13 101 12 [1,4,0,8,11,2,0,6,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177090 : Forces 13 101 12 [1,4,0,8,0,2,11,6,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step265014 : Forces 13 101 13 [1,4,0,8,0,2,0,6,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265015 : Forces 13 101 13 [1,4,12,8,0,2,0,6,11,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step265016 : Forces 13 101 13 [1,4,0,8,12,2,0,6,11,9,7,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step265017 : Forces 13 101 13 [1,4,0,8,0,2,12,6,11,9,7,3] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step177091 : Forces 13 101 12 [1,4,0,8,0,2,0,6,11,9,7,3] [] Required := by
  refine splitGap ?_ step265014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265015⟩, True.intro⟩, step265016⟩, True.intro⟩, step265017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110191 : Forces 13 101 11 [1,4,0,8,0,2,0,6,0,9,7,3] [] Required := by
  refine splitGap ?_ step177087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177088⟩, True.intro⟩, step177089⟩, True.intro⟩, step177090⟩, True.intro⟩, step177091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57934 : Forces 13 101 10 [1,4,0,8,0,2,0,6,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110191
  decide +kernel

theorem step26507 : Forces 13 101 9 [1,4,0,8,0,2,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step57929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57930⟩, True.intro⟩, step57931⟩, True.intro⟩, step57932⟩, True.intro⟩, step57933⟩, step57934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26508 : Forces 13 101 9 [1,4,0,0,8,2,0,6,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26509 : Forces 13 101 9 [1,4,0,0,0,2,8,6,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step57935 : Forces 13 101 10 [1,4,0,0,0,2,0,6,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57936 : Forces 13 101 10 [1,4,9,0,0,2,0,6,8,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step177092 : Forces 13 101 12 [1,4,0,9,0,2,0,6,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265018 : Forces 13 101 13 [1,4,11,9,0,2,0,6,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265019 : Forces 13 101 13 [1,4,11,9,12,2,0,6,8,0,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265020 : Forces 13 101 13 [1,4,11,9,0,2,12,6,8,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265021 : Forces 13 101 13 [1,4,11,9,0,2,0,6,8,12,7,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step177093 : Forces 13 101 12 [1,4,11,9,0,2,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step265018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265019⟩, True.intro⟩, step265020⟩, True.intro⟩, True.intro⟩, step265021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177094 : Forces 13 101 12 [1,4,0,9,11,2,0,6,8,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step177095 : Forces 13 101 12 [1,4,0,9,0,2,11,6,8,0,7,3] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step177096 : Forces 13 101 12 [1,4,0,9,0,2,0,6,8,11,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110192 : Forces 13 101 11 [1,4,0,9,0,2,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step177092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177093⟩, True.intro⟩, step177094⟩, True.intro⟩, step177095⟩, True.intro⟩, True.intro⟩, step177096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57937 : Forces 13 101 10 [1,4,0,9,0,2,0,6,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110192
  decide +kernel

theorem step265022 : Forces 13 101 13 [1,4,0,0,9,2,0,6,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354948 : Forces 13 101 14 [1,4,12,0,9,2,0,6,8,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354949 : Forces 13 101 14 [1,4,12,13,9,2,0,6,8,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354950 : Forces 13 101 14 [1,4,12,0,9,2,13,6,8,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x326292314816a38a51878c41862083102),(1,p 0x5294)] ?_
  decide +kernel

theorem step433355 : Forces 13 101 16 [1,4,12,0,9,2,0,6,8,13,7,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step433356 : Forces 13 101 16 [1,4,12,15,9,2,0,6,8,13,7,3] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step433357 : Forces 13 101 16 [1,4,12,0,9,2,15,6,8,13,7,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step406835 : Forces 13 101 15 [1,4,12,0,9,2,0,6,8,13,7,3] [] Required := by
  refine splitGap ?_ step433355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433356⟩, True.intro⟩, True.intro⟩, step433357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354951 : Forces 13 101 14 [1,4,12,0,9,2,0,6,8,13,7,3] [] Required := by
  refine advance 7 9 ?_ step406835
  decide +kernel

theorem step265023 : Forces 13 101 13 [1,4,12,0,9,2,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step354948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354949⟩, True.intro⟩, True.intro⟩, step354950⟩, True.intro⟩, True.intro⟩, step354951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265024 : Forces 13 101 13 [1,4,0,12,9,2,0,6,8,0,7,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step265025 : Forces 13 101 13 [1,4,0,0,9,2,12,6,8,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step354952 : Forces 13 101 14 [1,4,0,0,9,2,0,6,8,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step433358 : Forces 13 101 16 [1,4,13,0,9,2,0,6,8,12,7,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step433359 : Forces 13 101 16 [1,4,13,15,9,2,0,6,8,12,7,3] [] Required := by
  refine collision 0 4 7 11 33 ?_
  decide +kernel

theorem step433360 : Forces 13 101 16 [1,4,13,0,9,2,15,6,8,12,7,3] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step406836 : Forces 13 101 15 [1,4,13,0,9,2,0,6,8,12,7,3] [] Required := by
  refine splitGap ?_ step433358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433359⟩, True.intro⟩, True.intro⟩, step433360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354953 : Forces 13 101 14 [1,4,13,0,9,2,0,6,8,12,7,3] [] Required := by
  refine advance 7 9 ?_ step406836
  decide +kernel

theorem step354954 : Forces 13 101 14 [1,4,0,13,9,2,0,6,8,12,7,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step354955 : Forces 13 101 14 [1,4,0,0,9,2,13,6,8,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step265026 : Forces 13 101 13 [1,4,0,0,9,2,0,6,8,12,7,3] [] Required := by
  refine splitGap ?_ step354952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354953⟩, step354954⟩, True.intro⟩, True.intro⟩, step354955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177097 : Forces 13 101 12 [1,4,0,0,9,2,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step265022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265023⟩, step265024⟩, True.intro⟩, True.intro⟩, step265025⟩, True.intro⟩, True.intro⟩, step265026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110193 : Forces 13 101 11 [1,4,0,0,9,2,0,6,8,0,7,3] [] Required := by
  refine advance 4 6 ?_ step177097
  decide +kernel

theorem step57938 : Forces 13 101 10 [1,4,0,0,9,2,0,6,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110193
  decide +kernel

theorem step57939 : Forces 13 101 10 [1,4,0,0,0,2,9,6,8,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x64c524529044f24418820c2),(1,p 0x5a943491c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step57940 : Forces 13 101 10 [1,4,0,0,0,2,0,6,8,9,7,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26510 : Forces 13 101 9 [1,4,0,0,0,2,0,6,8,0,7,3] [] Required := by
  refine splitGap ?_ step57935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57936⟩, step57937⟩, step57938⟩, True.intro⟩, step57939⟩, True.intro⟩, True.intro⟩, step57940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57941 : Forces 13 101 10 [1,4,0,0,0,2,0,6,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177098 : Forces 13 101 12 [1,4,9,0,0,2,0,6,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step177099 : Forces 13 101 12 [1,4,9,11,0,2,0,6,0,8,7,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step177100 : Forces 13 101 12 [1,4,9,0,11,2,0,6,0,8,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177101 : Forces 13 101 12 [1,4,9,0,0,2,11,6,0,8,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177102 : Forces 13 101 12 [1,4,9,0,0,2,0,6,11,8,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110194 : Forces 13 101 11 [1,4,9,0,0,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step177098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177099⟩, step177100⟩, True.intro⟩, step177101⟩, True.intro⟩, step177102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57942 : Forces 13 101 10 [1,4,9,0,0,2,0,6,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110194
  decide +kernel

theorem step177103 : Forces 13 101 12 [1,4,0,9,0,2,0,6,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177104 : Forces 13 101 12 [1,4,11,9,0,2,0,6,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step265027 : Forces 13 101 13 [1,4,0,9,11,2,0,6,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265028 : Forces 13 101 13 [1,4,12,9,11,2,0,6,0,8,7,3] [] Required := by
  refine priced 21 [(1,p 0xc98941324e610728839039c6),(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step265029 : Forces 13 101 13 [1,4,0,9,11,2,12,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step265030 : Forces 13 101 13 [1,4,0,9,11,2,0,6,12,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step177105 : Forces 13 101 12 [1,4,0,9,11,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step265027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265029⟩, True.intro⟩, step265030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265031 : Forces 13 101 13 [1,4,0,9,0,2,11,6,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265032 : Forces 13 101 13 [1,4,12,9,0,2,11,6,0,8,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step265033 : Forces 13 101 13 [1,4,0,9,12,2,11,6,0,8,7,3] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step265034 : Forces 13 101 13 [1,4,0,9,0,2,11,6,12,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step177106 : Forces 13 101 12 [1,4,0,9,0,2,11,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step265031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265032⟩, True.intro⟩, step265033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265035 : Forces 13 101 13 [1,4,0,9,0,2,0,6,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265036 : Forces 13 101 13 [1,4,12,9,0,2,0,6,11,8,7,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step354956 : Forces 13 101 14 [1,4,0,9,12,2,0,6,11,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step354957 : Forces 13 101 14 [1,4,13,9,12,2,0,6,11,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354958 : Forces 13 101 14 [1,4,0,9,12,2,13,6,11,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265037 : Forces 13 101 13 [1,4,0,9,12,2,0,6,11,8,7,3] [] Required := by
  refine splitGap ?_ step354956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265038 : Forces 13 101 13 [1,4,0,9,0,2,12,6,11,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step177107 : Forces 13 101 12 [1,4,0,9,0,2,0,6,11,8,7,3] [] Required := by
  refine splitGap ?_ step265035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265036⟩, True.intro⟩, step265037⟩, True.intro⟩, step265038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110195 : Forces 13 101 11 [1,4,0,9,0,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step177103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177104⟩, True.intro⟩, step177105⟩, True.intro⟩, step177106⟩, True.intro⟩, step177107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57943 : Forces 13 101 10 [1,4,0,9,0,2,0,6,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110195
  decide +kernel

theorem step265039 : Forces 13 101 13 [1,4,0,0,9,2,0,6,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step354959 : Forces 13 101 14 [1,4,12,0,9,2,0,6,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step406837 : Forces 13 101 15 [1,4,12,13,9,2,0,6,0,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step406838 : Forces 13 101 15 [1,4,12,13,9,2,14,6,0,8,7,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step406839 : Forces 13 101 15 [1,4,12,13,9,2,0,6,14,8,7,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step354960 : Forces 13 101 14 [1,4,12,13,9,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step406837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406838⟩, True.intro⟩, step406839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354961 : Forces 13 101 14 [1,4,12,0,9,2,13,6,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step406840 : Forces 13 101 15 [1,4,12,0,9,2,0,6,13,8,7,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406841 : Forces 13 101 15 [1,4,12,14,9,2,0,6,13,8,7,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step406842 : Forces 13 101 15 [1,4,12,0,9,2,14,6,13,8,7,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step354962 : Forces 13 101 14 [1,4,12,0,9,2,0,6,13,8,7,3] [] Required := by
  refine splitGap ?_ step406840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406841⟩, True.intro⟩, True.intro⟩, step406842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265040 : Forces 13 101 13 [1,4,12,0,9,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step354959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354960⟩, True.intro⟩, True.intro⟩, step354961⟩, True.intro⟩, step354962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354963 : Forces 13 101 14 [1,4,0,12,9,2,0,6,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354964 : Forces 13 101 14 [1,4,13,12,9,2,0,6,0,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354965 : Forces 13 101 14 [1,4,0,12,9,2,13,6,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step354966 : Forces 13 101 14 [1,4,0,12,9,2,0,6,13,8,7,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step265041 : Forces 13 101 13 [1,4,0,12,9,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step354963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354965⟩, True.intro⟩, step354966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265042 : Forces 13 101 13 [1,4,0,0,9,2,12,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step265043 : Forces 13 101 13 [1,4,0,0,9,2,0,6,12,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step177108 : Forces 13 101 12 [1,4,0,0,9,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step265039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265040⟩, step265041⟩, True.intro⟩, True.intro⟩, step265042⟩, True.intro⟩, step265043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110196 : Forces 13 101 11 [1,4,0,0,9,2,0,6,0,8,7,3] [] Required := by
  refine advance 4 6 ?_ step177108
  decide +kernel

theorem step57944 : Forces 13 101 10 [1,4,0,0,9,2,0,6,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step110196
  decide +kernel

theorem step57945 : Forces 13 101 10 [1,4,0,0,0,2,9,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step57946 : Forces 13 101 10 [1,4,0,0,0,2,0,6,9,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step26511 : Forces 13 101 9 [1,4,0,0,0,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step57941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57942⟩, step57943⟩, step57944⟩, True.intro⟩, step57945⟩, True.intro⟩, step57946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12041 : Forces 13 101 8 [1,4,0,0,0,2,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step26505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26506⟩, step26507⟩, step26508⟩, True.intro⟩, step26509⟩, True.intro⟩, step26510⟩, step26511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12042 : Forces 13 101 8 [1,4,0,0,0,2,0,0,6,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26512 : Forces 13 101 9 [1,4,7,0,0,2,0,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step26513 : Forces 13 101 9 [1,4,7,8,0,2,0,0,6,0,0,3] [] Required := by
  refine priced 5000 [(190,p 0x659314932992730f18a40c51862883142),(63,p 0x1964c524aa641cc3c62902946),(380,p 0xcb262924d320e61e3148),(63,p 0xcb262924d120e61a3148),(190,p 0xc94a513448398314a)] ?_
  decide +kernel

theorem step26514 : Forces 13 101 9 [1,4,7,0,8,2,0,0,6,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step26515 : Forces 13 101 9 [1,4,7,0,0,2,8,0,6,0,0,3] [] Required := by
  refine priced 10000 [(128,p 0x659314932520e29062678e41872083902),(641,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6593149264a0e25061e68841842082102),(256,p 0x6593149264a0e21061e68841842082102),(1026,p 0x32529421081a2108)] ?_
  decide +kernel

theorem step26516 : Forces 13 101 9 [1,4,7,0,0,2,0,8,6,0,0,3] [] Required := by
  refine priced 10003 [(385,p 0x659314918a41324e62268c41862083102),(769,p 0x659314914a41324e61e68841842082102),(384,p 0x32a94a48f1ce61a2108),(385,p 0xc94a50f1ce61a2108)] ?_
  decide +kernel

theorem step26517 : Forces 13 101 9 [1,4,7,0,0,2,0,0,6,8,0,3] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255324e61e68a41842082102),(3,p 0xc98b5133c73986922106),(1,p 0x16b5913c7398314a)] ?_
  decide +kernel

theorem step26518 : Forces 13 101 9 [1,4,7,0,0,2,0,0,6,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12043 : Forces 13 101 8 [1,4,7,0,0,2,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step26512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26513⟩, step26514⟩, True.intro⟩, step26515⟩, step26516⟩, True.intro⟩, step26517⟩, step26518⟩, True.intro⟩
  decide +kernel

theorem step26519 : Forces 13 101 9 [1,4,0,7,0,2,0,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26520 : Forces 13 101 9 [1,4,8,7,0,2,0,0,6,0,0,3] [] Required := by
  refine priced 10000 [(141,p 0x65931493299273111ca40c51862883142),(141,p 0x65931492a992730f18a40c51862883142),(986,p 0x1964c524aa649cc3c62902946),(140,p 0xcb262924d320e61e3148)] ?_
  decide +kernel

theorem step26521 : Forces 13 101 9 [1,4,0,7,8,2,0,0,6,0,0,3] [] Required := by
  refine priced 10002 [(213,p 0x659314932c98730a39451c83c718838c2),(567,p 0x65931492e992730839439c834618830c2),(1631,p 0x325294),(213,p 0x2e5294)] ?_
  decide +kernel

theorem step26522 : Forces 13 101 9 [1,4,0,7,0,2,8,0,6,0,0,3] [] Required := by
  refine priced 9997 [(270,p 0x6593149325a0e29062641483c618830c2),(271,p 0x65931492a4a0e25061e394824418820c2),(810,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26523 : Forces 13 101 9 [1,4,0,7,0,2,0,8,6,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step26524 : Forces 13 101 9 [1,4,0,7,0,2,0,0,6,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d265528e622394834618830c2),(416,p 0x64c5a862d255324e61e394824418820c2),(417,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step57947 : Forces 13 101 10 [1,4,0,7,0,2,0,0,6,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57948 : Forces 13 101 10 [1,4,9,7,0,2,0,0,6,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1931493299273111ca40c51862883142),(384,p 0x325a924d120e61a3148),(1154,p 0x3252924d120e61a2948)] ?_
  decide +kernel

theorem step57949 : Forces 13 101 10 [1,4,0,7,9,2,0,0,6,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57950 : Forces 13 101 10 [1,4,0,7,0,2,9,0,6,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57951 : Forces 13 101 10 [1,4,0,7,0,2,0,9,6,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(555,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step110197 : Forces 13 101 11 [1,4,0,7,0,2,0,0,6,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110198 : Forces 13 101 11 [1,4,10,7,0,2,0,0,6,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110199 : Forces 13 101 11 [1,4,0,7,10,2,0,0,6,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step110200 : Forces 13 101 11 [1,4,0,7,0,2,10,0,6,9,8,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step110201 : Forces 13 101 11 [1,4,0,7,0,2,0,10,6,9,8,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step57952 : Forces 13 101 10 [1,4,0,7,0,2,0,0,6,9,8,3] [] Required := by
  refine splitGap ?_ step110197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110198⟩, True.intro⟩, step110199⟩, True.intro⟩, step110200⟩, step110201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26525 : Forces 13 101 9 [1,4,0,7,0,2,0,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step57947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57948⟩, True.intro⟩, step57949⟩, True.intro⟩, step57950⟩, step57951⟩, True.intro⟩, step57952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12044 : Forces 13 101 8 [1,4,0,7,0,2,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step26519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26520⟩, True.intro⟩, step26521⟩, True.intro⟩, step26522⟩, step26523⟩, True.intro⟩, step26524⟩, step26525⟩, True.intro⟩
  decide +kernel

theorem step26526 : Forces 13 101 9 [1,4,0,0,7,2,0,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step26527 : Forces 13 101 9 [1,4,8,0,7,2,0,0,6,0,0,3] [] Required := by
  refine priced 10000 [(556,p 0x659314932a92730939478c41862083102),(277,p 0x65931492a990730839468c41852082902),(556,p 0x65529492239ce),(833,p 0x19294a2239ce),(556,p 0x64a52839ce)] ?_
  decide +kernel

theorem step26528 : Forces 13 101 9 [1,4,0,8,7,2,0,0,6,0,0,3] [] Required := by
  refine priced 10002 [(213,p 0x659314932c98730a39451c83c718838c2),(567,p 0x65931492e992730839439c834618830c2),(1631,p 0x325294),(213,p 0x2e5294)] ?_
  decide +kernel

theorem step26529 : Forces 13 101 9 [1,4,0,0,7,2,8,0,6,0,0,3] [] Required := by
  refine priced 9999 [(345,p 0x659314932620e29061482913c718838c2),(172,p 0x659314932520e250612828f3c618830c2),(604,p 0x1964a524990838b1c318818c2),(258,p 0x659294910840b1c318818c2)] ?_
  decide +kernel

theorem step26530 : Forces 13 101 9 [1,4,0,0,7,2,0,8,6,0,0,3] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314918a41324e610728d24318818c2),(238,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26531 : Forces 13 101 9 [1,4,0,0,7,2,0,0,6,8,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step110202 : Forces 13 101 11 [1,4,0,0,7,2,0,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step110203 : Forces 13 101 11 [1,4,10,0,7,2,0,0,6,0,8,3] [] Required := by
  refine priced 16 [(1,p 0x19314932992730939478c41862083102),(1,p 0xb94a4933c73982108),(1,p 0xa94a4933c73982108),(1,p 0xa94a4913c73982108)] ?_
  decide +kernel

theorem step110204 : Forces 13 101 11 [1,4,0,10,7,2,0,0,6,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step354967 : Forces 13 101 14 [1,4,0,0,7,2,10,0,6,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354968 : Forces 13 101 14 [1,4,13,0,7,2,10,0,6,0,8,3] [] Required := by
  refine priced 13 [(1,p 0xc98a499290714830941478c41862083102)] ?_
  decide +kernel

theorem step354969 : Forces 13 101 14 [1,4,0,13,7,2,10,0,6,0,8,3] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9283894184a0a34618830c2),(834,p 0xa5284210)] ?_
  decide +kernel

theorem step354970 : Forces 13 101 14 [1,4,0,0,7,2,10,13,6,0,8,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step354971 : Forces 13 101 14 [1,4,0,0,7,2,10,0,6,13,8,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step265044 : Forces 13 101 13 [1,4,0,0,7,2,10,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step354967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354968⟩, step354969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354970⟩, True.intro⟩, step354971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177109 : Forces 13 101 12 [1,4,0,0,7,2,10,0,6,0,8,3] [] Required := by
  refine advance 5 7 ?_ step265044
  decide +kernel

theorem step110205 : Forces 13 101 11 [1,4,0,0,7,2,10,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step177109
  decide +kernel

theorem step110206 : Forces 13 101 11 [1,4,0,0,7,2,0,10,6,0,8,3] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41528e612728f34618830c2),(179,p 0x19314916a41324e610728d24318818c2),(714,p 0xa52818c6)] ?_
  decide +kernel

theorem step265045 : Forces 13 101 13 [1,4,0,0,7,2,0,0,6,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265046 : Forces 13 101 13 [1,4,12,0,7,2,0,0,6,10,8,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step265047 : Forces 13 101 13 [1,4,0,12,7,2,0,0,6,10,8,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step265048 : Forces 13 101 13 [1,4,0,0,7,2,12,0,6,10,8,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step265049 : Forces 13 101 13 [1,4,0,0,7,2,0,12,6,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step177110 : Forces 13 101 12 [1,4,0,0,7,2,0,0,6,10,8,3] [] Required := by
  refine splitGap ?_ step265045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265046⟩, step265047⟩, True.intro⟩, True.intro⟩, step265048⟩, step265049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110207 : Forces 13 101 11 [1,4,0,0,7,2,0,0,6,10,8,3] [] Required := by
  refine advance 10 12 ?_ step177110
  decide +kernel

theorem step57953 : Forces 13 101 10 [1,4,0,0,7,2,0,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step110202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110203⟩, step110204⟩, True.intro⟩, True.intro⟩, step110205⟩, step110206⟩, True.intro⟩, step110207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26532 : Forces 13 101 9 [1,4,0,0,7,2,0,0,6,0,8,3] [] Required := by
  refine advance 4 6 ?_ step57953
  decide +kernel

theorem step12045 : Forces 13 101 8 [1,4,0,0,7,2,0,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step26526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26527⟩, step26528⟩, True.intro⟩, True.intro⟩, step26529⟩, step26530⟩, True.intro⟩, step26531⟩, step26532⟩, True.intro⟩
  decide +kernel

end Pure13L101
