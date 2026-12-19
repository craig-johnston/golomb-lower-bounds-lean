import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9305 : Forces 13 101 7 [0,1,0,0,0,4,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594c939889e58a310b),(1,p 0x196534c839879a4883109),(1,p 0x194d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step47900 : Forces 13 101 9 [6,1,0,0,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47901 : Forces 13 101 9 [6,1,8,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(106,p 0x65965324e62278c41862083102),(264,p 0x65965324e62268c41862082902),(582,p 0x6594d320e61e68841842082102),(53,p 0x6594d120e61e68841842082102),(318,p 0x329a6890730d24420c2104),(952,p 0x5d34cf1ce61a2108)] ?_
  decide +kernel

theorem step98046 : Forces 13 101 10 [6,1,0,8,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98047 : Forces 13 101 10 [6,1,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step98048 : Forces 13 101 10 [6,1,0,8,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step164018 : Forces 13 101 11 [6,1,0,8,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164019 : Forces 13 101 11 [6,1,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step164020 : Forces 13 101 11 [6,1,0,8,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step250944 : Forces 13 101 12 [6,1,0,8,0,4,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250945 : Forces 13 101 12 [6,1,11,8,0,4,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step250946 : Forces 13 101 12 [6,1,0,8,11,4,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step250947 : Forces 13 101 12 [6,1,0,8,0,4,9,10,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314922394824418820c2),(834,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step250948 : Forces 13 101 12 [6,1,0,8,0,4,9,10,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x324a5025271e314824418818c2),(1,p 0x1725281e314824418818c2)] ?_
  decide +kernel

theorem step164021 : Forces 13 101 11 [6,1,0,8,0,4,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step250944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250945⟩, True.intro⟩, step250946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250947⟩, step250948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164022 : Forces 13 101 11 [6,1,0,8,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 9998 [(120,p 0x19314932620e31062a49483c718838c2),(121,p 0x19314932620e29062649483c718830c2),(1084,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step164023 : Forces 13 101 11 [6,1,0,8,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step98049 : Forces 13 101 10 [6,1,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164019⟩, True.intro⟩, step164020⟩, True.intro⟩, True.intro⟩, step164021⟩, step164022⟩, step164023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164024 : Forces 13 101 11 [6,1,0,8,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164025 : Forces 13 101 11 [6,1,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164026 : Forces 13 101 11 [6,1,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0992730839441c834618828c2),(196,p 0x1964c4a0992730839439c82c518820c2),(392,p 0xcb24a5044839839ca24418818c2),(197,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step250949 : Forces 13 101 12 [6,1,0,8,0,4,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250950 : Forces 13 101 12 [6,1,11,8,0,4,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step250951 : Forces 13 101 12 [6,1,0,8,11,4,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step347780 : Forces 13 101 13 [6,1,0,8,0,4,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347781 : Forces 13 101 13 [6,1,12,8,0,4,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step347782 : Forces 13 101 13 [6,1,0,8,12,4,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step347783 : Forces 13 101 13 [6,1,0,8,0,4,10,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step250952 : Forces 13 101 12 [6,1,0,8,0,4,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step347780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347781⟩, True.intro⟩, step347782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250953 : Forces 13 101 12 [6,1,0,8,0,4,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164027 : Forces 13 101 11 [6,1,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step250949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250950⟩, True.intro⟩, step250951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250952⟩, step250953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164028 : Forces 13 101 11 [6,1,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x19314918a41324e622394834618820c2),(334,p 0x19314918a41324e62239482c518820c2),(666,p 0xc98a49320e61e314824418820c2)] ?_
  decide +kernel

theorem step164029 : Forces 13 101 11 [6,1,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e314824418818c2)] ?_
  decide +kernel

theorem step98050 : Forces 13 101 10 [6,1,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step164024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164025⟩, True.intro⟩, step164026⟩, True.intro⟩, step164027⟩, True.intro⟩, step164028⟩, step164029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98051 : Forces 13 101 10 [6,1,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(54,p 0x32629265930e626414834618830c2),(484,p 0x32629265324e622394834618820c2),(107,p 0x32629265324e61e394824418820c2),(645,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step98052 : Forces 13 101 10 [6,1,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 20 [(3,p 0x1955120e61e314824418820c2),(1,p 0x9a278e730d14a40e18c4),(1,p 0x1344739c314a)] ?_
  decide +kernel

theorem step47902 : Forces 13 101 9 [6,1,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98047⟩, True.intro⟩, step98048⟩, True.intro⟩, step98049⟩, step98050⟩, step98051⟩, step98052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98053 : Forces 13 101 10 [6,1,0,0,8,4,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step98054 : Forces 13 101 10 [6,1,9,0,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(635,p 0x32cb2990730839478c41862083102),(317,p 0x329a278e73073942908),(1111,p 0x65344739c2108),(2858,p 0x9a239ce)] ?_
  decide +kernel

theorem step98055 : Forces 13 101 10 [6,1,0,9,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step98056 : Forces 13 101 10 [6,1,0,0,8,4,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(364,p 0x32cb24a0e250612828f34618828c2),(545,p 0x19653250710830d24418818c2),(182,p 0x195d3210710830d24418818c2),(545,p 0x19553210710830d1c318818c2),(364,p 0x154c842048e18c4)] ?_
  decide +kernel

theorem step164030 : Forces 13 101 11 [6,1,0,0,8,4,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step164031 : Forces 13 101 11 [6,1,10,0,8,4,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0992730939478c41862083102),(2,p 0xca64a504473982908),(3,p 0xc92948739c2108),(4,p 0x94a439ce)] ?_
  decide +kernel

theorem step164032 : Forces 13 101 11 [6,1,0,10,8,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0992730839441c834618828c2),(196,p 0x1964c4a0992730839439c82c518820c2),(392,p 0xcb24a5044839839ca24418818c2),(197,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step164033 : Forces 13 101 11 [6,1,0,0,8,4,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250954 : Forces 13 101 12 [6,1,0,0,8,4,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250955 : Forces 13 101 12 [6,1,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step250956 : Forces 13 101 12 [6,1,0,11,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step250957 : Forces 13 101 12 [6,1,0,0,8,4,11,9,10,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x326292314814a38f34618828c2),(715,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step250958 : Forces 13 101 12 [6,1,0,0,8,4,0,9,10,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step164034 : Forces 13 101 11 [6,1,0,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step250954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250955⟩, step250956⟩, True.intro⟩, True.intro⟩, step250957⟩, True.intro⟩, True.intro⟩, step250958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164035 : Forces 13 101 11 [6,1,0,0,8,4,0,9,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x12948739c48e18c4),(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step98057 : Forces 13 101 10 [6,1,0,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step164030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164031⟩, step164032⟩, True.intro⟩, True.intro⟩, step164033⟩, True.intro⟩, step164034⟩, step164035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164036 : Forces 13 101 11 [6,1,0,0,8,4,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step164037 : Forces 13 101 11 [6,1,10,0,8,4,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x19314932992730839468c41862082902),(715,p 0x18a5113c73982108),(714,p 0x14a5113c73982108),(714,p 0x529444739c2108),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step164038 : Forces 13 101 11 [6,1,0,10,8,4,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(323,p 0x19314932a92730939441c834618828c2),(322,p 0x19314932992730839439c834618820c2),(645,p 0xc98a49344839839ca24418818c2)] ?_
  decide +kernel

theorem step250959 : Forces 13 101 12 [6,1,0,0,8,4,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250960 : Forces 13 101 12 [6,1,11,0,8,4,10,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step250961 : Forces 13 101 12 [6,1,0,11,8,4,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x64c524c9283894184a0a34618828c2),(953,p 0x3262924c841c420c24418818c2),(952,p 0x4210)] ?_
  decide +kernel

theorem step403185 : Forces 13 101 14 [6,1,0,0,8,4,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step403186 : Forces 13 101 14 [6,1,13,0,8,4,10,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step403187 : Forces 13 101 14 [6,1,0,13,8,4,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step403188 : Forces 13 101 14 [6,1,0,0,8,4,10,11,9,13,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347784 : Forces 13 101 13 [6,1,0,0,8,4,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step403185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403186⟩, step403187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250962 : Forces 13 101 12 [6,1,0,0,8,4,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step347784
  decide +kernel

theorem step250963 : Forces 13 101 12 [6,1,0,0,8,4,10,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164039 : Forces 13 101 11 [6,1,0,0,8,4,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step250959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250960⟩, step250961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250962⟩, True.intro⟩, step250963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250964 : Forces 13 101 12 [6,1,0,0,8,4,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250965 : Forces 13 101 12 [6,1,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step250966 : Forces 13 101 12 [6,1,0,11,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step403189 : Forces 13 101 14 [6,1,0,0,8,4,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449177 : Forces 13 101 17 [6,1,13,0,8,4,11,10,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449178 : Forces 13 101 17 [6,1,13,16,8,4,11,10,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step449179 : Forces 13 101 17 [6,1,13,0,8,4,11,10,9,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step444368 : Forces 13 101 16 [6,1,13,0,8,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step449177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431746 : Forces 13 101 15 [6,1,13,0,8,4,11,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step444368
  decide +kernel

theorem step403190 : Forces 13 101 14 [6,1,13,0,8,4,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step431746
  decide +kernel

theorem step403191 : Forces 13 101 14 [6,1,0,13,8,4,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step403192 : Forces 13 101 14 [6,1,0,0,8,4,11,10,9,13,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347785 : Forces 13 101 13 [6,1,0,0,8,4,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step403189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403190⟩, step403191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250967 : Forces 13 101 12 [6,1,0,0,8,4,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step347785
  decide +kernel

theorem step250968 : Forces 13 101 12 [6,1,0,0,8,4,0,10,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step164040 : Forces 13 101 11 [6,1,0,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step250964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250965⟩, step250966⟩, True.intro⟩, True.intro⟩, step250967⟩, True.intro⟩, True.intro⟩, step250968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164041 : Forces 13 101 11 [6,1,0,0,8,4,0,0,9,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step98058 : Forces 13 101 10 [6,1,0,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step164036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164037⟩, step164038⟩, True.intro⟩, True.intro⟩, step164039⟩, step164040⟩, True.intro⟩, step164041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98059 : Forces 13 101 10 [6,1,0,0,8,4,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step47903 : Forces 13 101 9 [6,1,0,0,8,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98054⟩, step98055⟩, True.intro⟩, True.intro⟩, step98056⟩, step98057⟩, step98058⟩, step98059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98060 : Forces 13 101 10 [6,1,0,0,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step98061 : Forces 13 101 10 [6,1,9,0,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32ca64a0e21061e68841842082102),(1428,p 0x154d121071a2108)] ?_
  decide +kernel

theorem step98062 : Forces 13 101 10 [6,1,0,9,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(588,p 0x32ca64a0e250622394824418820c2),(588,p 0x32ca64a0e21061e314824418820c2),(589,p 0x32ba6420e21061e314824418818c2)] ?_
  decide +kernel

theorem step98063 : Forces 13 101 10 [6,1,0,0,9,4,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(484,p 0x32caa4a0e250610828f2c518820c2),(806,p 0x19653250710830d24418818c2),(162,p 0x19553210710830d24418818c2),(322,p 0x194d3210710830b1c318818c2),(161,p 0x154c842048e18c4)] ?_
  decide +kernel

theorem step164042 : Forces 13 101 11 [6,1,0,0,0,4,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step164043 : Forces 13 101 11 [6,1,10,0,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step250969 : Forces 13 101 12 [6,1,0,10,0,4,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250970 : Forces 13 101 12 [6,1,11,10,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step250971 : Forces 13 101 12 [6,1,0,10,11,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step250972 : Forces 13 101 12 [6,1,0,10,0,4,8,9,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314922394824418820c2),(834,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step250973 : Forces 13 101 12 [6,1,0,10,0,4,8,9,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x324a5025271e314824418818c2),(1,p 0x1725281e314824418818c2)] ?_
  decide +kernel

theorem step164044 : Forces 13 101 11 [6,1,0,10,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step250969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250970⟩, True.intro⟩, step250971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250972⟩, step250973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164045 : Forces 13 101 11 [6,1,0,0,10,4,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164046 : Forces 13 101 11 [6,1,0,0,0,4,8,9,10,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step164047 : Forces 13 101 11 [6,1,0,0,0,4,8,9,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a48e18c4)] ?_
  decide +kernel

theorem step98064 : Forces 13 101 10 [6,1,0,0,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step164042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164043⟩, step164044⟩, step164045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164046⟩, step164047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98065 : Forces 13 101 10 [6,1,0,0,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0x32629264c41c620c4d13c718830c2),(176,p 0x3262924c941c4a0c44d24418820c2),(526,p 0x3262924c941c420c3cd24418820c2),(527,p 0x3262924c941c420c3cd24418818c2),(350,p 0x21081a48e18c4)] ?_
  decide +kernel

theorem step98066 : Forces 13 101 10 [6,1,0,0,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step47904 : Forces 13 101 9 [6,1,0,0,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98061⟩, step98062⟩, step98063⟩, True.intro⟩, True.intro⟩, step98064⟩, step98065⟩, step98066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98067 : Forces 13 101 10 [6,1,0,0,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98068 : Forces 13 101 10 [6,1,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x32c98941324e62278c41862082902),(833,p 0x194c94a088e730d24420c2104),(833,p 0x3299294111ce61a2108),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step164048 : Forces 13 101 11 [6,1,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164049 : Forces 13 101 11 [6,1,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164050 : Forces 13 101 11 [6,1,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0992730839441c834618828c2),(196,p 0x1964c4a0992730839439c82c518820c2),(392,p 0xcb24a5044839839ca24418818c2),(197,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step250974 : Forces 13 101 12 [6,1,0,9,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250975 : Forces 13 101 12 [6,1,11,9,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step250976 : Forces 13 101 12 [6,1,0,9,11,4,10,8,0,0,3,2] [] Required := by
  refine priced 10000 [(465,p 0x659312818938c4984a4a3c718830c2),(698,p 0xcaa4a5024418818c2)] ?_
  decide +kernel

theorem step347786 : Forces 13 101 13 [6,1,0,9,0,4,10,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347787 : Forces 13 101 13 [6,1,12,9,0,4,10,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step347788 : Forces 13 101 13 [6,1,0,9,12,4,10,8,11,0,3,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step347789 : Forces 13 101 13 [6,1,0,9,0,4,10,8,11,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step250977 : Forces 13 101 12 [6,1,0,9,0,4,10,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step347786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347787⟩, True.intro⟩, step347788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250978 : Forces 13 101 12 [6,1,0,9,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164051 : Forces 13 101 11 [6,1,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step250974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250975⟩, True.intro⟩, step250976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250977⟩, step250978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164052 : Forces 13 101 11 [6,1,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step164053 : Forces 13 101 11 [6,1,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e314824418818c2)] ?_
  decide +kernel

theorem step98069 : Forces 13 101 10 [6,1,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164049⟩, True.intro⟩, step164050⟩, True.intro⟩, step164051⟩, True.intro⟩, step164052⟩, step164053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164054 : Forces 13 101 11 [6,1,0,0,9,4,0,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step164055 : Forces 13 101 11 [6,1,10,0,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730839468c41862082902),(1333,p 0xca64a504473982908),(667,p 0x94a439ce)] ?_
  decide +kernel

theorem step164056 : Forces 13 101 11 [6,1,0,10,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0992730839441c834618828c2),(196,p 0x1964c4a0992730839439c82c518820c2),(392,p 0xcb24a5044839839ca24418818c2),(197,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step164057 : Forces 13 101 11 [6,1,0,0,9,4,10,8,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250979 : Forces 13 101 12 [6,1,0,0,9,4,0,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250980 : Forces 13 101 12 [6,1,11,0,9,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step250981 : Forces 13 101 12 [6,1,0,11,9,4,0,8,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250982 : Forces 13 101 12 [6,1,0,0,9,4,11,8,10,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x19314918a40f34618820c2),(323,p 0x19314914a40d24418818c2),(645,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250983 : Forces 13 101 12 [6,1,0,0,9,4,0,8,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step164058 : Forces 13 101 11 [6,1,0,0,9,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step250979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250980⟩, step250981⟩, True.intro⟩, True.intro⟩, step250982⟩, True.intro⟩, True.intro⟩, step250983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164059 : Forces 13 101 11 [6,1,0,0,9,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step98070 : Forces 13 101 10 [6,1,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164055⟩, step164056⟩, True.intro⟩, True.intro⟩, step164057⟩, True.intro⟩, step164058⟩, step164059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164060 : Forces 13 101 11 [6,1,0,0,0,4,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step164061 : Forces 13 101 11 [6,1,10,0,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step250984 : Forces 13 101 12 [6,1,0,10,0,4,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250985 : Forces 13 101 12 [6,1,11,10,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step250986 : Forces 13 101 12 [6,1,0,10,11,4,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step250987 : Forces 13 101 12 [6,1,0,10,0,4,9,8,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314922394824418820c2),(834,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step250988 : Forces 13 101 12 [6,1,0,10,0,4,9,8,0,11,3,2] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step164062 : Forces 13 101 11 [6,1,0,10,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step250984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250985⟩, True.intro⟩, step250986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250987⟩, step250988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164063 : Forces 13 101 11 [6,1,0,0,10,4,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164064 : Forces 13 101 11 [6,1,0,0,0,4,9,8,10,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step164065 : Forces 13 101 11 [6,1,0,0,0,4,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step98071 : Forces 13 101 10 [6,1,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164061⟩, step164062⟩, step164063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164064⟩, step164065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164066 : Forces 13 101 11 [6,1,0,0,0,4,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step164067 : Forces 13 101 11 [6,1,10,0,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step164068 : Forces 13 101 11 [6,1,0,10,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step250989 : Forces 13 101 12 [6,1,0,0,10,4,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250990 : Forces 13 101 12 [6,1,11,0,10,4,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520992730939478c41862082902),(476,p 0xc98a48c520992730839468a41852082102),(477,p 0x62944473982108)] ?_
  decide +kernel

theorem step250991 : Forces 13 101 12 [6,1,0,11,10,4,0,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step250992 : Forces 13 101 12 [6,1,0,0,10,4,11,8,9,0,3,2] [] Required := by
  refine priced 10003 [(656,p 0x19314918a40f34618820c2),(492,p 0x19314914a40d24418818c2),(327,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step250993 : Forces 13 101 12 [6,1,0,0,10,4,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step164069 : Forces 13 101 11 [6,1,0,0,10,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step250989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250990⟩, step250991⟩, True.intro⟩, True.intro⟩, step250992⟩, True.intro⟩, True.intro⟩, step250993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164070 : Forces 13 101 11 [6,1,0,0,0,4,10,8,9,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step164071 : Forces 13 101 11 [6,1,0,0,0,4,0,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98072 : Forces 13 101 10 [6,1,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step164066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164067⟩, step164068⟩, step164069⟩, True.intro⟩, step164070⟩, True.intro⟩, True.intro⟩, step164071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98073 : Forces 13 101 10 [6,1,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x1925282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step47905 : Forces 13 101 9 [6,1,0,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98068⟩, step98069⟩, step98070⟩, True.intro⟩, step98071⟩, True.intro⟩, step98072⟩, step98073⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
