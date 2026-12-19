import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5984 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step5985 : Forces 13 101 7 [1,6,0,5,0,0,0,2,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5986 : Forces 13 101 7 [1,0,6,5,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(98,p 0x659312832ba2414820a31a3082),(98,p 0x6593128329a2414818a3162882),(196,p 0x6593128268a2314818a3122082),(981,p 0x65529282689a314814a3122082),(196,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step5987 : Forces 13 101 7 [1,0,0,5,6,0,0,2,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step28359 : Forces 13 101 9 [1,0,0,5,0,6,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step113413 : Forces 13 101 11 [1,8,0,5,0,6,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181148 : Forces 13 101 12 [1,8,10,5,0,6,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step181149 : Forces 13 101 12 [1,8,10,5,11,6,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step181150 : Forces 13 101 12 [1,8,10,5,0,6,11,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step269019 : Forces 13 101 13 [1,8,10,5,0,6,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step269020 : Forces 13 101 13 [1,8,10,5,12,6,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step269021 : Forces 13 101 13 [1,8,10,5,0,6,12,2,11,0,4,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step269022 : Forces 13 101 13 [1,8,10,5,0,6,0,2,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step181151 : Forces 13 101 12 [1,8,10,5,0,6,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step269019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269020⟩, True.intro⟩, step269021⟩, True.intro⟩, True.intro⟩, step269022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181152 : Forces 13 101 12 [1,8,10,5,0,6,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step113414 : Forces 13 101 11 [1,8,10,5,0,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181149⟩, True.intro⟩, step181150⟩, True.intro⟩, step181151⟩, step181152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113415 : Forces 13 101 11 [1,8,0,5,10,6,0,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step181153 : Forces 13 101 12 [1,8,0,5,0,6,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step181154 : Forces 13 101 12 [1,8,11,5,0,6,10,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step181155 : Forces 13 101 12 [1,8,0,5,11,6,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step181156 : Forces 13 101 12 [1,8,0,5,0,6,10,2,11,0,4,3] [] Required := by
  refine priced 9997 [(714,p 0x64c52462902d4722414834518828c2),(357,p 0x325a9229481a314824418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step181157 : Forces 13 101 12 [1,8,0,5,0,6,10,2,0,11,4,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step113416 : Forces 13 101 11 [1,8,0,5,0,6,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181154⟩, True.intro⟩, step181155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181156⟩, step181157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181158 : Forces 13 101 12 [1,8,0,5,0,6,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358467 : Forces 13 101 14 [1,8,11,5,0,6,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step358468 : Forces 13 101 14 [1,8,11,5,13,6,0,2,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step358469 : Forces 13 101 14 [1,8,11,5,0,6,13,2,10,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step358470 : Forces 13 101 14 [1,8,11,5,0,6,0,2,10,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step269023 : Forces 13 101 13 [1,8,11,5,0,6,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358468⟩, True.intro⟩, step358469⟩, True.intro⟩, True.intro⟩, step358470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181159 : Forces 13 101 12 [1,8,11,5,0,6,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step269023
  decide +kernel

theorem step181160 : Forces 13 101 12 [1,8,0,5,11,6,0,2,10,0,4,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step181161 : Forces 13 101 12 [1,8,0,5,0,6,11,2,10,0,4,3] [] Required := by
  refine priced 9997 [(714,p 0x64c52462902d4722414834518828c2),(357,p 0x325a9229481a314824418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step181162 : Forces 13 101 12 [1,8,0,5,0,6,0,2,10,11,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step113417 : Forces 13 101 11 [1,8,0,5,0,6,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step181158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181159⟩, True.intro⟩, step181160⟩, True.intro⟩, step181161⟩, True.intro⟩, True.intro⟩, step181162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181163 : Forces 13 101 12 [1,8,0,5,0,6,0,2,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181164 : Forces 13 101 12 [1,8,11,5,0,6,0,2,0,10,4,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step181165 : Forces 13 101 12 [1,8,0,5,11,6,0,2,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step181166 : Forces 13 101 12 [1,8,0,5,0,6,11,2,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step181167 : Forces 13 101 12 [1,8,0,5,0,6,0,2,11,10,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step113418 : Forces 13 101 11 [1,8,0,5,0,6,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step181163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181164⟩, True.intro⟩, step181165⟩, True.intro⟩, step181166⟩, True.intro⟩, step181167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60789 : Forces 13 101 10 [1,8,0,5,0,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113414⟩, True.intro⟩, step113415⟩, True.intro⟩, step113416⟩, True.intro⟩, step113417⟩, step113418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28360 : Forces 13 101 9 [1,8,0,5,0,6,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60789
  decide +kernel

theorem step28361 : Forces 13 101 9 [1,0,8,5,0,6,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x32c98941524e622414818a3162882),(313,p 0x32c98941324e622314818a3122082),(312,p 0x32b94941320e61a314814a3122082),(313,p 0x195494a0890730d18a4122082),(313,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step28362 : Forces 13 101 9 [1,0,0,5,8,6,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step28363 : Forces 13 101 9 [1,0,0,5,0,6,8,2,0,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x32c98940c49c624c4c829089a3082),(263,p 0xca64a5034529048e1882),(264,p 0x32992940529448e1882),(526,p 0xa52838a1082),(789,p 0xa1082)] ?_
  decide +kernel

theorem step28364 : Forces 13 101 9 [1,0,0,5,0,6,0,2,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082)] ?_
  decide +kernel

theorem step60790 : Forces 13 101 10 [1,0,0,5,0,6,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step181168 : Forces 13 101 12 [1,9,0,5,0,6,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181169 : Forces 13 101 12 [1,9,11,5,0,6,0,2,0,8,4,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step181170 : Forces 13 101 12 [1,9,0,5,11,6,0,2,0,8,4,3] [] Required := by
  refine priced 42 [(1,p 0x64c4a0a92730839441c834618830c2),(2,p 0x64c4a0a92730839441c834518828c2),(1,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step408650 : Forces 13 101 15 [1,9,0,5,0,6,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408651 : Forces 13 101 15 [1,9,14,5,0,6,11,2,0,8,4,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step408652 : Forces 13 101 15 [1,9,0,5,14,6,11,2,0,8,4,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step408653 : Forces 13 101 15 [1,9,0,5,0,6,11,2,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step358471 : Forces 13 101 14 [1,9,0,5,0,6,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408651⟩, True.intro⟩, step408652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269024 : Forces 13 101 13 [1,9,0,5,0,6,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358471
  decide +kernel

theorem step181171 : Forces 13 101 12 [1,9,0,5,0,6,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269024
  decide +kernel

theorem step181172 : Forces 13 101 12 [1,9,0,5,0,6,0,2,11,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113419 : Forces 13 101 11 [1,9,0,5,0,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181169⟩, True.intro⟩, step181170⟩, True.intro⟩, step181171⟩, True.intro⟩, step181172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60791 : Forces 13 101 10 [1,9,0,5,0,6,0,2,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step113419
  decide +kernel

theorem step113420 : Forces 13 101 11 [1,0,9,5,0,6,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step113421 : Forces 13 101 11 [1,10,9,5,0,6,0,2,0,8,4,3] [] Required := by
  refine priced 10001 [(769,p 0x1729282241cc3462902946),(769,p 0x1529282241cc3462902946),(770,p 0xa94941120e61a2948),(384,p 0x41ce)] ?_
  decide +kernel

theorem step113422 : Forces 13 101 11 [1,0,9,5,10,6,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113423 : Forces 13 101 11 [1,0,9,5,0,6,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113424 : Forces 13 101 11 [1,0,9,5,0,6,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60792 : Forces 13 101 10 [1,0,9,5,0,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113421⟩, True.intro⟩, True.intro⟩, step113422⟩, True.intro⟩, step113423⟩, True.intro⟩, step113424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60793 : Forces 13 101 10 [1,0,0,5,9,6,0,2,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step60794 : Forces 13 101 10 [1,0,0,5,0,6,9,2,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step60795 : Forces 13 101 10 [1,0,0,5,0,6,0,2,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28365 : Forces 13 101 9 [1,0,0,5,0,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60791⟩, step60792⟩, True.intro⟩, step60793⟩, True.intro⟩, step60794⟩, True.intro⟩, step60795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12998 : Forces 13 101 8 [1,0,0,5,0,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28360⟩, step28361⟩, True.intro⟩, step28362⟩, True.intro⟩, step28363⟩, True.intro⟩, step28364⟩, step28365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5988 : Forces 13 101 7 [1,0,0,5,0,6,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12998
  decide +kernel

theorem step5989 : Forces 13 101 7 [1,0,0,5,0,0,6,2,0,0,4,3] [] Required := by
  refine priced 10000 [(714,p 0x65931281693934482906962882),(715,p 0x3299294112c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step5990 : Forces 13 101 7 [1,0,0,5,0,0,0,2,6,0,4,3] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x44631848a1082),(111,p 0x1118c60a1082),(223,p 0x18c60a1082)] ?_
  decide +kernel

theorem step28366 : Forces 13 101 9 [1,0,0,5,0,0,0,2,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step28367 : Forces 13 101 9 [1,8,0,5,0,0,0,2,0,6,4,3] [] Required := by
  refine priced 9 [(1,p 0x1931282689e31482c418820c2),(1,p 0x1134529418c6),(1,p 0xf34529418c6),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step28368 : Forces 13 101 9 [1,0,8,5,0,0,0,2,0,6,4,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step28369 : Forces 13 101 9 [1,0,0,5,8,0,0,2,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step60796 : Forces 13 101 10 [1,0,0,5,0,8,0,2,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step60797 : Forces 13 101 10 [1,9,0,5,0,8,0,2,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step60798 : Forces 13 101 10 [1,0,9,5,0,8,0,2,0,6,4,3] [] Required := by
  refine priced 10003 [(31,p 0xc98941928e622414818a3162882),(438,p 0xc98941320e622414818a3162882),(625,p 0xc98941320e61a314814a3122082),(1250,p 0x41ce14a50a1082)] ?_
  decide +kernel

theorem step60799 : Forces 13 101 10 [1,0,0,5,9,8,0,2,0,6,4,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step60800 : Forces 13 101 10 [1,0,0,5,0,8,9,2,0,6,4,3] [] Required := by
  refine priced 9998 [(357,p 0xc98940b49c4a4c4482906962882),(714,p 0x64b4a04a4e4462905922082),(715,p 0x529448a1082)] ?_
  decide +kernel

theorem step60801 : Forces 13 101 10 [1,0,0,5,0,8,0,2,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28370 : Forces 13 101 9 [1,0,0,5,0,8,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step60796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60797⟩, step60798⟩, True.intro⟩, step60799⟩, True.intro⟩, step60800⟩, True.intro⟩, step60801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28371 : Forces 13 101 9 [1,0,0,5,0,0,8,2,0,6,4,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step28372 : Forces 13 101 9 [1,0,0,5,0,0,0,2,8,6,4,3] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step12999 : Forces 13 101 8 [1,0,0,5,0,0,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step28366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28367⟩, step28368⟩, True.intro⟩, step28369⟩, step28370⟩, step28371⟩, True.intro⟩, step28372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5991 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step12999
  decide +kernel

theorem step2285 : Forces 13 101 6 [1,0,0,5,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step5984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5985⟩, step5986⟩, True.intro⟩, step5987⟩, step5988⟩, step5989⟩, True.intro⟩, step5990⟩, step5991⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
