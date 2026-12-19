import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43355 : Forces 13 101 9 [1,0,0,6,0,7,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step153264 : Forces 13 101 11 [1,8,0,6,0,7,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step234516 : Forces 13 101 12 [1,8,10,6,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234517 : Forces 13 101 12 [1,8,10,6,11,7,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step234518 : Forces 13 101 12 [1,8,10,6,0,7,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step329864 : Forces 13 101 13 [1,8,10,6,0,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329865 : Forces 13 101 13 [1,8,10,6,12,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329866 : Forces 13 101 13 [1,8,10,6,0,7,12,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329867 : Forces 13 101 13 [1,8,10,6,0,7,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234519 : Forces 13 101 12 [1,8,10,6,0,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329865⟩, True.intro⟩, step329866⟩, True.intro⟩, True.intro⟩, step329867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234520 : Forces 13 101 12 [1,8,10,6,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153265 : Forces 13 101 11 [1,8,10,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234517⟩, True.intro⟩, step234518⟩, step234519⟩, True.intro⟩, step234520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234521 : Forces 13 101 12 [1,8,0,6,10,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234522 : Forces 13 101 12 [1,8,11,6,10,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step329868 : Forces 13 101 13 [1,8,0,6,10,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329869 : Forces 13 101 13 [1,8,12,6,10,7,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step329870 : Forces 13 101 13 [1,8,0,6,10,7,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329871 : Forces 13 101 13 [1,8,0,6,10,7,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234523 : Forces 13 101 12 [1,8,0,6,10,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329870⟩, True.intro⟩, step329871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329872 : Forces 13 101 13 [1,8,0,6,10,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329873 : Forces 13 101 13 [1,8,12,6,10,7,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step329874 : Forces 13 101 13 [1,8,0,6,10,7,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step329875 : Forces 13 101 13 [1,8,0,6,10,7,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234524 : Forces 13 101 12 [1,8,0,6,10,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329874⟩, True.intro⟩, True.intro⟩, step329875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234525 : Forces 13 101 12 [1,8,0,6,10,7,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153266 : Forces 13 101 11 [1,8,0,6,10,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234523⟩, step234524⟩, True.intro⟩, step234525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234526 : Forces 13 101 12 [1,8,0,6,0,7,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234527 : Forces 13 101 12 [1,8,11,6,0,7,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step234528 : Forces 13 101 12 [1,8,0,6,11,7,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step329876 : Forces 13 101 13 [1,8,0,6,0,7,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329877 : Forces 13 101 13 [1,8,12,6,0,7,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step329878 : Forces 13 101 13 [1,8,0,6,12,7,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step329879 : Forces 13 101 13 [1,8,0,6,0,7,10,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234529 : Forces 13 101 12 [1,8,0,6,0,7,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329877⟩, True.intro⟩, step329878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234530 : Forces 13 101 12 [1,8,0,6,0,7,10,0,4,11,3,2] [] Required := by
  refine priced 10000 [(294,p 0x32520e25061e39482c418820c2),(1765,p 0x1321071a294824318818c2),(882,p 0x4a1034529018c6)] ?_
  decide +kernel

theorem step153267 : Forces 13 101 11 [1,8,0,6,0,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234527⟩, True.intro⟩, step234528⟩, True.intro⟩, True.intro⟩, step234529⟩, True.intro⟩, step234530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234531 : Forces 13 101 12 [1,8,0,6,0,7,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329880 : Forces 13 101 13 [1,8,11,6,0,7,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329881 : Forces 13 101 13 [1,8,11,6,12,7,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step329882 : Forces 13 101 13 [1,8,11,6,0,7,12,10,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step329883 : Forces 13 101 13 [1,8,11,6,0,7,0,10,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234532 : Forces 13 101 12 [1,8,11,6,0,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329881⟩, True.intro⟩, step329882⟩, True.intro⟩, True.intro⟩, step329883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329884 : Forces 13 101 13 [1,8,0,6,11,7,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329885 : Forces 13 101 13 [1,8,12,6,11,7,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step395003 : Forces 13 101 14 [1,8,0,6,11,7,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395004 : Forces 13 101 14 [1,8,13,6,11,7,12,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step395005 : Forces 13 101 14 [1,8,0,6,11,7,12,10,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329886 : Forces 13 101 13 [1,8,0,6,11,7,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329887 : Forces 13 101 13 [1,8,0,6,11,7,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234533 : Forces 13 101 12 [1,8,0,6,11,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329886⟩, True.intro⟩, True.intro⟩, step329887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329888 : Forces 13 101 13 [1,8,0,6,0,7,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329889 : Forces 13 101 13 [1,8,12,6,0,7,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step329890 : Forces 13 101 13 [1,8,0,6,12,7,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step329891 : Forces 13 101 13 [1,8,0,6,0,7,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234534 : Forces 13 101 12 [1,8,0,6,0,7,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329889⟩, True.intro⟩, step329890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234535 : Forces 13 101 12 [1,8,0,6,0,7,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153268 : Forces 13 101 11 [1,8,0,6,0,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234532⟩, True.intro⟩, step234533⟩, True.intro⟩, step234534⟩, True.intro⟩, True.intro⟩, step234535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153269 : Forces 13 101 11 [1,8,0,6,0,7,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step90152 : Forces 13 101 10 [1,8,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153265⟩, True.intro⟩, step153266⟩, True.intro⟩, step153267⟩, step153268⟩, True.intro⟩, step153269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43356 : Forces 13 101 9 [1,8,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90152
  decide +kernel

theorem step90153 : Forces 13 101 10 [1,0,8,6,0,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step234536 : Forces 13 101 12 [1,9,8,6,0,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234537 : Forces 13 101 12 [1,9,8,6,11,7,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step234538 : Forces 13 101 12 [1,9,8,6,0,7,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329892 : Forces 13 101 13 [1,9,8,6,0,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329893 : Forces 13 101 13 [1,9,8,6,12,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329894 : Forces 13 101 13 [1,9,8,6,0,7,12,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step329895 : Forces 13 101 13 [1,9,8,6,0,7,0,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234539 : Forces 13 101 12 [1,9,8,6,0,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329893⟩, True.intro⟩, step329894⟩, True.intro⟩, True.intro⟩, step329895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234540 : Forces 13 101 12 [1,9,8,6,0,7,0,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step153270 : Forces 13 101 11 [1,9,8,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234537⟩, True.intro⟩, step234538⟩, step234539⟩, True.intro⟩, step234540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90154 : Forces 13 101 10 [1,9,8,6,0,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153270
  decide +kernel

theorem step90155 : Forces 13 101 10 [1,0,8,6,9,7,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step90156 : Forces 13 101 10 [1,0,8,6,0,7,9,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153271 : Forces 13 101 11 [1,0,8,6,0,7,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step329896 : Forces 13 101 13 [1,10,8,6,0,7,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step329897 : Forces 13 101 13 [1,10,8,6,12,7,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329898 : Forces 13 101 13 [1,10,8,6,0,7,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329899 : Forces 13 101 13 [1,10,8,6,0,7,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234541 : Forces 13 101 12 [1,10,8,6,0,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329897⟩, True.intro⟩, step329898⟩, True.intro⟩, True.intro⟩, step329899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153272 : Forces 13 101 11 [1,10,8,6,0,7,0,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234541
  decide +kernel

theorem step153273 : Forces 13 101 11 [1,0,8,6,10,7,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step153274 : Forces 13 101 11 [1,0,8,6,0,7,10,9,4,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x326292314822394818a3162882),(869,p 0x32629229481e314814a3122082),(653,p 0xa1082)] ?_
  decide +kernel

theorem step153275 : Forces 13 101 11 [1,0,8,6,0,7,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90157 : Forces 13 101 10 [1,0,8,6,0,7,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153272⟩, True.intro⟩, True.intro⟩, step153273⟩, True.intro⟩, step153274⟩, True.intro⟩, True.intro⟩, step153275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90158 : Forces 13 101 10 [1,0,8,6,0,7,0,0,4,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43357 : Forces 13 101 9 [1,0,8,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90154⟩, True.intro⟩, True.intro⟩, step90155⟩, True.intro⟩, step90156⟩, step90157⟩, True.intro⟩, step90158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90159 : Forces 13 101 10 [1,0,0,6,8,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step234542 : Forces 13 101 12 [1,9,0,6,8,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234543 : Forces 13 101 12 [1,9,11,6,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step329900 : Forces 13 101 13 [1,9,0,6,8,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329901 : Forces 13 101 13 [1,9,12,6,8,7,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step329902 : Forces 13 101 13 [1,9,0,6,8,7,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step329903 : Forces 13 101 13 [1,9,0,6,8,7,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234544 : Forces 13 101 12 [1,9,0,6,8,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329902⟩, True.intro⟩, step329903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234545 : Forces 13 101 12 [1,9,0,6,8,7,0,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step234546 : Forces 13 101 12 [1,9,0,6,8,7,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step153276 : Forces 13 101 11 [1,9,0,6,8,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234544⟩, step234545⟩, True.intro⟩, step234546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90160 : Forces 13 101 10 [1,9,0,6,8,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153276
  decide +kernel

theorem step90161 : Forces 13 101 10 [1,0,9,6,8,7,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step153277 : Forces 13 101 11 [1,0,0,6,8,7,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step329904 : Forces 13 101 13 [1,10,0,6,8,7,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329905 : Forces 13 101 13 [1,10,12,6,8,7,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step329906 : Forces 13 101 13 [1,10,0,6,8,7,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step329907 : Forces 13 101 13 [1,10,0,6,8,7,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234547 : Forces 13 101 12 [1,10,0,6,8,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329906⟩, True.intro⟩, step329907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153278 : Forces 13 101 11 [1,10,0,6,8,7,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234547
  decide +kernel

theorem step153279 : Forces 13 101 11 [1,0,10,6,8,7,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153280 : Forces 13 101 11 [1,0,0,6,8,7,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step153281 : Forces 13 101 11 [1,0,0,6,8,7,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90162 : Forces 13 101 10 [1,0,0,6,8,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153278⟩, step153279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153280⟩, True.intro⟩, step153281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90163 : Forces 13 101 10 [1,0,0,6,8,7,0,9,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90164 : Forces 13 101 10 [1,0,0,6,8,7,0,0,4,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43358 : Forces 13 101 9 [1,0,0,6,8,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90160⟩, step90161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90162⟩, step90163⟩, True.intro⟩, step90164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90165 : Forces 13 101 10 [1,0,0,6,0,7,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step234548 : Forces 13 101 12 [1,9,0,6,0,7,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step329908 : Forces 13 101 13 [1,9,11,6,0,7,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329909 : Forces 13 101 13 [1,9,11,6,12,7,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step329910 : Forces 13 101 13 [1,9,11,6,0,7,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step329911 : Forces 13 101 13 [1,9,11,6,0,7,8,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234549 : Forces 13 101 12 [1,9,11,6,0,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329909⟩, True.intro⟩, True.intro⟩, step329910⟩, True.intro⟩, step329911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329912 : Forces 13 101 13 [1,9,0,6,11,7,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329913 : Forces 13 101 13 [1,9,12,6,11,7,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step329914 : Forces 13 101 13 [1,9,0,6,11,7,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step329915 : Forces 13 101 13 [1,9,0,6,11,7,8,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234550 : Forces 13 101 12 [1,9,0,6,11,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329914⟩, True.intro⟩, step329915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234551 : Forces 13 101 12 [1,9,0,6,0,7,8,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234552 : Forces 13 101 12 [1,9,0,6,0,7,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153282 : Forces 13 101 11 [1,9,0,6,0,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234549⟩, True.intro⟩, step234550⟩, True.intro⟩, True.intro⟩, step234551⟩, True.intro⟩, step234552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90166 : Forces 13 101 10 [1,9,0,6,0,7,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153282
  decide +kernel

theorem step90167 : Forces 13 101 10 [1,0,9,6,0,7,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step90168 : Forces 13 101 10 [1,0,0,6,9,7,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90169 : Forces 13 101 10 [1,0,0,6,0,7,8,9,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90170 : Forces 13 101 10 [1,0,0,6,0,7,8,0,4,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3c62904922082),(1,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step43359 : Forces 13 101 9 [1,0,0,6,0,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90166⟩, step90167⟩, True.intro⟩, step90168⟩, True.intro⟩, True.intro⟩, step90169⟩, True.intro⟩, step90170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90171 : Forces 13 101 10 [1,0,0,6,0,7,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step234553 : Forces 13 101 12 [1,9,0,6,0,7,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step395006 : Forces 13 101 14 [1,9,11,6,0,7,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step395007 : Forces 13 101 14 [1,9,11,6,13,7,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step395008 : Forces 13 101 14 [1,9,11,6,0,7,13,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step395009 : Forces 13 101 14 [1,9,11,6,0,7,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step329916 : Forces 13 101 13 [1,9,11,6,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395007⟩, True.intro⟩, step395008⟩, True.intro⟩, True.intro⟩, step395009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234554 : Forces 13 101 12 [1,9,11,6,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329916
  decide +kernel

theorem step234555 : Forces 13 101 12 [1,9,0,6,11,7,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step395010 : Forces 13 101 14 [1,9,0,6,0,7,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395011 : Forces 13 101 14 [1,9,13,6,0,7,11,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step395012 : Forces 13 101 14 [1,9,0,6,13,7,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395013 : Forces 13 101 14 [1,9,0,6,0,7,11,8,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329917 : Forces 13 101 13 [1,9,0,6,0,7,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395011⟩, True.intro⟩, step395012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234556 : Forces 13 101 12 [1,9,0,6,0,7,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329917
  decide +kernel

theorem step234557 : Forces 13 101 12 [1,9,0,6,0,7,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153283 : Forces 13 101 11 [1,9,0,6,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234554⟩, True.intro⟩, step234555⟩, True.intro⟩, step234556⟩, True.intro⟩, True.intro⟩, step234557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90172 : Forces 13 101 10 [1,9,0,6,0,7,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153283
  decide +kernel

theorem step90173 : Forces 13 101 10 [1,0,9,6,0,7,0,8,4,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step90174 : Forces 13 101 10 [1,0,0,6,9,7,0,8,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90175 : Forces 13 101 10 [1,0,0,6,0,7,9,8,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90176 : Forces 13 101 10 [1,0,0,6,0,7,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43360 : Forces 13 101 9 [1,0,0,6,0,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90172⟩, step90173⟩, True.intro⟩, step90174⟩, True.intro⟩, step90175⟩, True.intro⟩, True.intro⟩, step90176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43361 : Forces 13 101 9 [1,0,0,6,0,7,0,0,4,8,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19371 : Forces 13 101 8 [1,0,0,6,0,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43356⟩, step43357⟩, True.intro⟩, step43358⟩, True.intro⟩, step43359⟩, step43360⟩, True.intro⟩, step43361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43362 : Forces 13 101 9 [1,0,0,6,0,0,7,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step153284 : Forces 13 101 11 [1,8,0,6,0,0,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step234558 : Forces 13 101 12 [1,8,10,6,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step329918 : Forces 13 101 13 [1,8,10,6,11,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329919 : Forces 13 101 13 [1,8,10,6,11,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329920 : Forces 13 101 13 [1,8,10,6,11,0,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329921 : Forces 13 101 13 [1,8,10,6,11,0,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234559 : Forces 13 101 12 [1,8,10,6,11,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329919⟩, True.intro⟩, step329920⟩, True.intro⟩, step329921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234560 : Forces 13 101 12 [1,8,10,6,0,11,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step234561 : Forces 13 101 12 [1,8,10,6,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step234562 : Forces 13 101 12 [1,8,10,6,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153285 : Forces 13 101 11 [1,8,10,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234559⟩, step234560⟩, True.intro⟩, step234561⟩, True.intro⟩, step234562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234563 : Forces 13 101 12 [1,8,0,6,10,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329922 : Forces 13 101 13 [1,8,11,6,10,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329923 : Forces 13 101 13 [1,8,11,6,10,12,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step329924 : Forces 13 101 13 [1,8,11,6,10,0,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329925 : Forces 13 101 13 [1,8,11,6,10,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234564 : Forces 13 101 12 [1,8,11,6,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329923⟩, True.intro⟩, step329924⟩, True.intro⟩, step329925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329926 : Forces 13 101 13 [1,8,0,6,10,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329927 : Forces 13 101 13 [1,8,12,6,10,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step329928 : Forces 13 101 13 [1,8,0,6,10,11,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step329929 : Forces 13 101 13 [1,8,0,6,10,11,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234565 : Forces 13 101 12 [1,8,0,6,10,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329928⟩, True.intro⟩, step329929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329930 : Forces 13 101 13 [1,8,0,6,10,0,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329931 : Forces 13 101 13 [1,8,12,6,10,0,7,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step329932 : Forces 13 101 13 [1,8,0,6,10,12,7,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step329933 : Forces 13 101 13 [1,8,0,6,10,0,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234566 : Forces 13 101 12 [1,8,0,6,10,0,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329931⟩, True.intro⟩, True.intro⟩, step329932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234567 : Forces 13 101 12 [1,8,0,6,10,0,7,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153286 : Forces 13 101 11 [1,8,0,6,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234564⟩, True.intro⟩, True.intro⟩, step234565⟩, True.intro⟩, step234566⟩, True.intro⟩, step234567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234568 : Forces 13 101 12 [1,8,0,6,0,10,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234569 : Forces 13 101 12 [1,8,11,6,0,10,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step234570 : Forces 13 101 12 [1,8,0,6,11,10,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step329934 : Forces 13 101 13 [1,8,0,6,0,10,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329935 : Forces 13 101 13 [1,8,12,6,0,10,7,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step329936 : Forces 13 101 13 [1,8,0,6,12,10,7,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step329937 : Forces 13 101 13 [1,8,0,6,0,10,7,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234571 : Forces 13 101 12 [1,8,0,6,0,10,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329935⟩, True.intro⟩, step329936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234572 : Forces 13 101 12 [1,8,0,6,0,10,7,0,4,11,3,2] [] Required := by
  refine priced 10002 [(323,p 0x32520e25061e39482c418820c2),(967,p 0x1325071e314824318818c2),(968,p 0x1321071a294824318818c2)] ?_
  decide +kernel

theorem step153287 : Forces 13 101 11 [1,8,0,6,0,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234569⟩, True.intro⟩, step234570⟩, True.intro⟩, True.intro⟩, step234571⟩, True.intro⟩, step234572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234573 : Forces 13 101 12 [1,8,0,6,0,0,7,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234574 : Forces 13 101 12 [1,8,11,6,0,0,7,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step234575 : Forces 13 101 12 [1,8,0,6,11,0,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step329938 : Forces 13 101 13 [1,8,0,6,0,11,7,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329939 : Forces 13 101 13 [1,8,12,6,0,11,7,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step329940 : Forces 13 101 13 [1,8,0,6,12,11,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step329941 : Forces 13 101 13 [1,8,0,6,0,11,7,10,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step234576 : Forces 13 101 12 [1,8,0,6,0,11,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329939⟩, True.intro⟩, step329940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234577 : Forces 13 101 12 [1,8,0,6,0,0,7,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153288 : Forces 13 101 11 [1,8,0,6,0,0,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234574⟩, True.intro⟩, step234575⟩, step234576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153289 : Forces 13 101 11 [1,8,0,6,0,0,7,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step90177 : Forces 13 101 10 [1,8,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153285⟩, True.intro⟩, step153286⟩, step153287⟩, True.intro⟩, step153288⟩, True.intro⟩, step153289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43363 : Forces 13 101 9 [1,8,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90177
  decide +kernel

theorem step90178 : Forces 13 101 10 [1,0,8,6,0,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step234578 : Forces 13 101 12 [1,9,8,6,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step234579 : Forces 13 101 12 [1,9,8,6,11,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step234580 : Forces 13 101 12 [1,9,8,6,0,11,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step234581 : Forces 13 101 12 [1,9,8,6,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step234582 : Forces 13 101 12 [1,9,8,6,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step153290 : Forces 13 101 11 [1,9,8,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234579⟩, step234580⟩, True.intro⟩, step234581⟩, True.intro⟩, step234582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90179 : Forces 13 101 10 [1,9,8,6,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153290
  decide +kernel

theorem step90180 : Forces 13 101 10 [1,0,8,6,9,0,7,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step90181 : Forces 13 101 10 [1,0,8,6,0,9,7,0,4,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step153291 : Forces 13 101 11 [1,0,8,6,0,0,7,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step329942 : Forces 13 101 13 [1,10,8,6,0,0,7,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step329943 : Forces 13 101 13 [1,10,8,6,12,0,7,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329944 : Forces 13 101 13 [1,10,8,6,0,12,7,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329945 : Forces 13 101 13 [1,10,8,6,0,0,7,9,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234583 : Forces 13 101 12 [1,10,8,6,0,0,7,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329943⟩, step329944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153292 : Forces 13 101 11 [1,10,8,6,0,0,7,9,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234583
  decide +kernel

theorem step153293 : Forces 13 101 11 [1,0,8,6,10,0,7,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step153294 : Forces 13 101 11 [1,0,8,6,0,10,7,9,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step153295 : Forces 13 101 11 [1,0,8,6,0,0,7,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step90182 : Forces 13 101 10 [1,0,8,6,0,0,7,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153292⟩, True.intro⟩, True.intro⟩, step153293⟩, step153294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90183 : Forces 13 101 10 [1,0,8,6,0,0,7,0,4,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43364 : Forces 13 101 9 [1,0,8,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90179⟩, True.intro⟩, True.intro⟩, step90180⟩, step90181⟩, True.intro⟩, step90182⟩, True.intro⟩, step90183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90184 : Forces 13 101 10 [1,0,0,6,8,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step234584 : Forces 13 101 12 [1,9,0,6,8,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329946 : Forces 13 101 13 [1,9,11,6,8,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329947 : Forces 13 101 13 [1,9,11,6,8,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step395014 : Forces 13 101 14 [1,9,11,6,8,0,7,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395015 : Forces 13 101 14 [1,9,11,6,8,13,7,12,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step395016 : Forces 13 101 14 [1,9,11,6,8,0,7,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329948 : Forces 13 101 13 [1,9,11,6,8,0,7,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329949 : Forces 13 101 13 [1,9,11,6,8,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234585 : Forces 13 101 12 [1,9,11,6,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329947⟩, True.intro⟩, step329948⟩, True.intro⟩, step329949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329950 : Forces 13 101 13 [1,9,0,6,8,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329951 : Forces 13 101 13 [1,9,12,6,8,11,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step329952 : Forces 13 101 13 [1,9,0,6,8,11,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step329953 : Forces 13 101 13 [1,9,0,6,8,11,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234586 : Forces 13 101 12 [1,9,0,6,8,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329952⟩, True.intro⟩, step329953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329954 : Forces 13 101 13 [1,9,0,6,8,0,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329955 : Forces 13 101 13 [1,9,12,6,8,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step329956 : Forces 13 101 13 [1,9,0,6,8,12,7,11,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step329957 : Forces 13 101 13 [1,9,0,6,8,0,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234587 : Forces 13 101 12 [1,9,0,6,8,0,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329955⟩, True.intro⟩, True.intro⟩, step329956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234588 : Forces 13 101 12 [1,9,0,6,8,0,7,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step153296 : Forces 13 101 11 [1,9,0,6,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234585⟩, True.intro⟩, True.intro⟩, step234586⟩, True.intro⟩, step234587⟩, True.intro⟩, step234588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90185 : Forces 13 101 10 [1,9,0,6,8,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153296
  decide +kernel

theorem step90186 : Forces 13 101 10 [1,0,9,6,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step153297 : Forces 13 101 11 [1,0,0,6,8,9,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step329958 : Forces 13 101 13 [1,10,0,6,8,9,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329959 : Forces 13 101 13 [1,10,12,6,8,9,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step329960 : Forces 13 101 13 [1,10,0,6,8,9,7,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step329961 : Forces 13 101 13 [1,10,0,6,8,9,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234589 : Forces 13 101 12 [1,10,0,6,8,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329960⟩, True.intro⟩, step329961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153298 : Forces 13 101 11 [1,10,0,6,8,9,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234589
  decide +kernel

theorem step153299 : Forces 13 101 11 [1,0,10,6,8,9,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step153300 : Forces 13 101 11 [1,0,0,6,8,9,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step153301 : Forces 13 101 11 [1,0,0,6,8,9,7,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step90187 : Forces 13 101 10 [1,0,0,6,8,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153298⟩, step153299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153300⟩, True.intro⟩, step153301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90188 : Forces 13 101 10 [1,0,0,6,8,0,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step90189 : Forces 13 101 10 [1,0,0,6,8,0,7,0,4,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43365 : Forces 13 101 9 [1,0,0,6,8,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90185⟩, step90186⟩, True.intro⟩, True.intro⟩, step90187⟩, True.intro⟩, step90188⟩, True.intro⟩, step90189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90190 : Forces 13 101 10 [1,0,0,6,0,8,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step234590 : Forces 13 101 12 [1,9,0,6,0,8,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step329962 : Forces 13 101 13 [1,9,11,6,0,8,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329963 : Forces 13 101 13 [1,9,11,6,12,8,7,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step329964 : Forces 13 101 13 [1,9,11,6,0,8,7,12,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step329965 : Forces 13 101 13 [1,9,11,6,0,8,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234591 : Forces 13 101 12 [1,9,11,6,0,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329963⟩, True.intro⟩, True.intro⟩, step329964⟩, True.intro⟩, step329965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329966 : Forces 13 101 13 [1,9,0,6,11,8,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329967 : Forces 13 101 13 [1,9,12,6,11,8,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step329968 : Forces 13 101 13 [1,9,0,6,11,8,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step329969 : Forces 13 101 13 [1,9,0,6,11,8,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234592 : Forces 13 101 12 [1,9,0,6,11,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329968⟩, True.intro⟩, step329969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234593 : Forces 13 101 12 [1,9,0,6,0,8,7,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234594 : Forces 13 101 12 [1,9,0,6,0,8,7,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153302 : Forces 13 101 11 [1,9,0,6,0,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234591⟩, True.intro⟩, step234592⟩, True.intro⟩, True.intro⟩, step234593⟩, True.intro⟩, step234594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90191 : Forces 13 101 10 [1,9,0,6,0,8,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153302
  decide +kernel

theorem step90192 : Forces 13 101 10 [1,0,9,6,0,8,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step90193 : Forces 13 101 10 [1,0,0,6,9,8,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90194 : Forces 13 101 10 [1,0,0,6,0,8,7,9,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90195 : Forces 13 101 10 [1,0,0,6,0,8,7,0,4,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3c62904922082),(1,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step43366 : Forces 13 101 9 [1,0,0,6,0,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90191⟩, step90192⟩, True.intro⟩, step90193⟩, True.intro⟩, True.intro⟩, step90194⟩, True.intro⟩, step90195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90196 : Forces 13 101 10 [1,0,0,6,0,0,7,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step234595 : Forces 13 101 12 [1,9,0,6,0,0,7,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step395017 : Forces 13 101 14 [1,9,11,6,0,0,7,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step395018 : Forces 13 101 14 [1,9,11,6,13,0,7,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step395019 : Forces 13 101 14 [1,9,11,6,0,13,7,8,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step395020 : Forces 13 101 14 [1,9,11,6,0,0,7,8,4,13,3,2] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step329970 : Forces 13 101 13 [1,9,11,6,0,0,7,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step395017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395018⟩, step395019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234596 : Forces 13 101 12 [1,9,11,6,0,0,7,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329970
  decide +kernel

theorem step234597 : Forces 13 101 12 [1,9,0,6,11,0,7,8,4,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step234598 : Forces 13 101 12 [1,9,0,6,0,11,7,8,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314726394834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step234599 : Forces 13 101 12 [1,9,0,6,0,0,7,8,4,11,3,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step153303 : Forces 13 101 11 [1,9,0,6,0,0,7,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234596⟩, True.intro⟩, step234597⟩, step234598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90197 : Forces 13 101 10 [1,9,0,6,0,0,7,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153303
  decide +kernel

theorem step90198 : Forces 13 101 10 [1,0,9,6,0,0,7,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step90199 : Forces 13 101 10 [1,0,0,6,9,0,7,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step90200 : Forces 13 101 10 [1,0,0,6,0,9,7,8,4,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c4c929079a3082),(435,p 0x64c5245a903c62905922082),(1304,p 0x38a1082)] ?_
  decide +kernel

theorem step90201 : Forces 13 101 10 [1,0,0,6,0,0,7,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43367 : Forces 13 101 9 [1,0,0,6,0,0,7,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90197⟩, step90198⟩, True.intro⟩, step90199⟩, step90200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43368 : Forces 13 101 9 [1,0,0,6,0,0,7,0,4,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0xc9683913c72905922082),(967,p 0x990838f34529048e1882),(968,p 0x890838f34529048a1082),(968,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step19372 : Forces 13 101 8 [1,0,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43363⟩, step43364⟩, True.intro⟩, step43365⟩, step43366⟩, True.intro⟩, step43367⟩, True.intro⟩, step43368⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
