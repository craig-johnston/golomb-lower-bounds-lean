import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5951 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step28293 : Forces 13 101 9 [1,6,0,5,0,0,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28294 : Forces 13 101 9 [1,6,8,5,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 4 [(1,p 0xc98b51529282289a2948)] ?_
  decide +kernel

theorem step28295 : Forces 13 101 9 [1,6,0,5,8,0,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step28296 : Forces 13 101 9 [1,6,0,5,0,8,0,2,0,4,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941528e622414834518828c2),(1,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step28297 : Forces 13 101 9 [1,6,0,5,0,0,8,2,0,4,0,3] [] Required := by
  refine priced 9999 [(714,p 0x64c5a8c98940b49c9a2414834518828c2),(357,p 0x3262d454a4a089a294824418820c2),(358,p 0x325ad434529418c6),(357,p 0xc96b50631818c6)] ?_
  decide +kernel

theorem step28298 : Forces 13 101 9 [1,6,0,5,0,0,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step60638 : Forces 13 101 10 [1,6,0,5,0,0,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step60639 : Forces 13 101 10 [1,6,9,5,0,0,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step60640 : Forces 13 101 10 [1,6,0,5,9,0,0,2,0,4,8,3] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step113194 : Forces 13 101 11 [1,6,0,5,0,9,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113195 : Forces 13 101 11 [1,6,10,5,0,9,0,2,0,4,8,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step113196 : Forces 13 101 11 [1,6,0,5,10,9,0,2,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113197 : Forces 13 101 11 [1,6,0,5,0,9,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113198 : Forces 13 101 11 [1,6,0,5,0,9,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60641 : Forces 13 101 10 [1,6,0,5,0,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113195⟩, True.intro⟩, step113196⟩, True.intro⟩, step113197⟩, True.intro⟩, step113198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60642 : Forces 13 101 10 [1,6,0,5,0,0,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60643 : Forces 13 101 10 [1,6,0,5,0,0,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28299 : Forces 13 101 9 [1,6,0,5,0,0,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60639⟩, True.intro⟩, step60640⟩, step60641⟩, step60642⟩, True.intro⟩, step60643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12956 : Forces 13 101 8 [1,6,0,5,0,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28294⟩, True.intro⟩, step28295⟩, step28296⟩, step28297⟩, True.intro⟩, step28298⟩, True.intro⟩, step28299⟩, True.intro⟩
  decide +kernel

theorem step5952 : Forces 13 101 7 [1,6,0,5,0,0,0,2,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12956
  decide +kernel

theorem step5953 : Forces 13 101 7 [1,0,6,5,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 10002 [(388,p 0xc98b519312832aa2414820a31a3082),(292,p 0xc98b5192d282289a314818a3162882),(48,p 0xc98b51529282289a314818a3122082),(583,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step5954 : Forces 13 101 7 [1,0,0,5,6,0,0,2,0,4,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b51931282a99062883106962882),(1,p 0xc98b51931282699062873105962882),(1,p 0xc98b5172d282689062873105962882)] ?_
  decide +kernel

theorem step5955 : Forces 13 101 7 [1,0,0,5,0,6,0,2,0,4,0,3] [] Required := by
  refine priced 10000 [(312,p 0xc98b51931282e51cc4482906962882),(313,p 0xc98b51931282a49cc4482906962882),(625,p 0xc98b51529282241cc3462904922082),(625,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5956 : Forces 13 101 7 [1,0,0,5,0,0,6,2,0,4,0,3] [] Required := by
  refine priced 10004 [(326,p 0xc98b51931281893954482907962882),(46,p 0xc98b51931281693934482907962882),(326,p 0xc98b51931281693934482906962882),(325,p 0x64c5a8a9294112c52904922082),(47,p 0xc98b5112c529048e1882),(256,p 0xc98b50f2c529048a1082),(883,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5957 : Forces 13 101 7 [1,0,0,5,0,0,0,2,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step12957 : Forces 13 101 8 [1,0,0,5,0,0,0,2,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step180813 : Forces 13 101 12 [1,7,0,5,0,0,0,2,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step180814 : Forces 13 101 12 [1,7,11,5,0,0,0,2,0,4,6,3] [] Required := by
  refine priced 5002 [(278,p 0x3262505513462902946),(1111,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step180815 : Forces 13 101 12 [1,7,0,5,11,0,0,2,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step268656 : Forces 13 101 13 [1,7,0,5,0,11,0,2,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step268657 : Forces 13 101 13 [1,7,12,5,0,11,0,2,0,4,6,3] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step408411 : Forces 13 101 15 [1,7,0,5,12,11,0,2,0,4,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408412 : Forces 13 101 15 [1,7,14,5,12,11,0,2,0,4,6,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step434015 : Forces 13 101 16 [1,7,0,5,12,11,14,2,0,4,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434016 : Forces 13 101 16 [1,7,15,5,12,11,14,2,0,4,6,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step434017 : Forces 13 101 16 [1,7,0,5,12,11,14,2,15,4,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step408413 : Forces 13 101 15 [1,7,0,5,12,11,14,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step434015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408414 : Forces 13 101 15 [1,7,0,5,12,11,0,2,14,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step358110 : Forces 13 101 14 [1,7,0,5,12,11,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step408411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408413⟩, True.intro⟩, step408414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268658 : Forces 13 101 13 [1,7,0,5,12,11,0,2,0,4,6,3] [] Required := by
  refine advance 9 12 ?_ step358110
  decide +kernel

theorem step268659 : Forces 13 101 13 [1,7,0,5,0,11,12,2,0,4,6,3] [] Required := by
  refine priced 9 [(1,p 0x326250252722314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step268660 : Forces 13 101 13 [1,7,0,5,0,11,0,2,12,4,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180816 : Forces 13 101 12 [1,7,0,5,0,11,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step268656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268657⟩, True.intro⟩, step268658⟩, True.intro⟩, step268659⟩, True.intro⟩, step268660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180817 : Forces 13 101 12 [1,7,0,5,0,0,11,2,0,4,6,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step180818 : Forces 13 101 12 [1,7,0,5,0,0,0,2,11,4,6,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step113199 : Forces 13 101 11 [1,7,0,5,0,0,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step180813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180814⟩, True.intro⟩, step180815⟩, step180816⟩, step180817⟩, True.intro⟩, step180818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60644 : Forces 13 101 10 [1,7,0,5,0,0,0,2,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step113199
  decide +kernel

theorem step28300 : Forces 13 101 9 [1,7,0,5,0,0,0,2,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step60644
  decide +kernel

theorem step12958 : Forces 13 101 8 [1,7,0,5,0,0,0,2,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step28300
  decide +kernel

theorem step12959 : Forces 13 101 8 [1,0,7,5,0,0,0,2,0,4,6,3] [] Required := by
  refine priced 10000 [(227,p 0x19312832aa2414820a3162882),(273,p 0x1931282689a314814a3122082),(1091,p 0x1529282289a314814a3122082)] ?_
  decide +kernel

theorem step12960 : Forces 13 101 8 [1,0,0,5,7,0,0,2,0,4,6,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step28301 : Forces 13 101 9 [1,0,0,5,0,7,0,2,0,4,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step28302 : Forces 13 101 9 [1,8,0,5,0,7,0,2,0,4,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28303 : Forces 13 101 9 [1,0,8,5,0,7,0,2,0,4,6,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step28304 : Forces 13 101 9 [1,0,0,5,8,7,0,2,0,4,6,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step28305 : Forces 13 101 9 [1,0,0,5,0,7,8,2,0,4,6,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step28306 : Forces 13 101 9 [1,0,0,5,0,7,0,2,8,4,6,3] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step12961 : Forces 13 101 8 [1,0,0,5,0,7,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step28301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28302⟩, step28303⟩, True.intro⟩, step28304⟩, True.intro⟩, step28305⟩, True.intro⟩, step28306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12962 : Forces 13 101 8 [1,0,0,5,0,0,7,2,0,4,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12963 : Forces 13 101 8 [1,0,0,5,0,0,0,2,7,4,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5958 : Forces 13 101 7 [1,0,0,5,0,0,0,2,0,4,6,3] [] Required := by
  refine splitGap ?_ step12957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12958⟩, step12959⟩, True.intro⟩, step12960⟩, step12961⟩, step12962⟩, True.intro⟩, step12963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2276 : Forces 13 101 6 [1,0,0,5,0,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step5951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5952⟩, step5953⟩, True.intro⟩, step5954⟩, step5955⟩, step5956⟩, True.intro⟩, step5957⟩, True.intro⟩, step5958⟩, True.intro⟩
  decide +kernel

theorem step5959 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step28307 : Forces 13 101 9 [1,6,0,0,5,0,0,2,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60645 : Forces 13 101 10 [1,6,8,0,5,0,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step60646 : Forces 13 101 10 [1,6,8,9,5,0,0,2,0,4,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step60647 : Forces 13 101 10 [1,6,8,0,5,9,0,2,0,4,0,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60648 : Forces 13 101 10 [1,6,8,0,5,0,9,2,0,4,0,3] [] Required := by
  refine priced 10001 [(909,p 0x3262d464b4a0524e44831468a41852082902),(455,p 0x64c5a8a94941120c5162106),(454,p 0x3262d43463142108)] ?_
  decide +kernel

theorem step60649 : Forces 13 101 10 [1,6,8,0,5,0,0,2,9,4,0,3] [] Required := by
  refine collision 0 3 7 10 15 ?_
  decide +kernel

theorem step60650 : Forces 13 101 10 [1,6,8,0,5,0,0,2,0,4,9,3] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(556,p 0xa9294113463142108),(1111,p 0x113463142108)] ?_
  decide +kernel

theorem step28308 : Forces 13 101 9 [1,6,8,0,5,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60646⟩, True.intro⟩, step60647⟩, step60648⟩, True.intro⟩, step60649⟩, True.intro⟩, step60650⟩, True.intro⟩
  decide +kernel

theorem step28309 : Forces 13 101 9 [1,6,0,8,5,0,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(148,p 0x64c5a8c9894174c8314418834618830c2),(98,p 0x64c5a8c9894154c8314418834618830c2),(148,p 0x64c5a8c9894154c8314418834518828c2),(197,p 0x64c5a8c989415448314418834518828c2),(49,p 0x64c5a8c969415448314418834518828c2),(148,p 0x64c5a8c96941544831441882c518828c2),(197,p 0x64c5a8c96941544831431882c518828c2)] ?_
  decide +kernel

theorem step60651 : Forces 13 101 10 [1,6,0,0,5,8,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113200 : Forces 13 101 11 [1,6,9,0,5,8,0,2,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step113201 : Forces 13 101 11 [1,6,9,10,5,8,0,2,0,4,0,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step113202 : Forces 13 101 11 [1,6,9,0,5,8,10,2,0,4,0,3] [] Required := by
  refine priced 10002 [(938,p 0x64c5a8a94940949c68a41842082102),(937,p 0x19316a2a52502527162106),(625,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step113203 : Forces 13 101 11 [1,6,9,0,5,8,0,2,10,4,0,3] [] Required := by
  refine collision 0 3 7 10 16 ?_
  decide +kernel

theorem step113204 : Forces 13 101 11 [1,6,9,0,5,8,0,2,0,4,10,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step60652 : Forces 13 101 10 [1,6,9,0,5,8,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step113200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113201⟩, True.intro⟩, True.intro⟩, step113202⟩, True.intro⟩, step113203⟩, True.intro⟩, step113204⟩, True.intro⟩
  decide +kernel

theorem step60653 : Forces 13 101 10 [1,6,0,9,5,8,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60654 : Forces 13 101 10 [1,6,0,0,5,8,9,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60655 : Forces 13 101 10 [1,6,0,0,5,8,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step60656 : Forces 13 101 10 [1,6,0,0,5,8,0,2,0,4,9,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28310 : Forces 13 101 9 [1,6,0,0,5,8,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60652⟩, step60653⟩, True.intro⟩, True.intro⟩, step60654⟩, True.intro⟩, step60655⟩, True.intro⟩, step60656⟩, True.intro⟩
  decide +kernel

theorem step60657 : Forces 13 101 10 [1,6,0,0,5,0,8,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step60658 : Forces 13 101 10 [1,6,9,0,5,0,8,2,0,4,0,3] [] Required := by
  refine priced 10001 [(909,p 0x3262d464b4a0524e44831468a41852082902),(455,p 0x64c5a8a94941120c5162106),(454,p 0x3262d43463142108)] ?_
  decide +kernel

theorem step60659 : Forces 13 101 10 [1,6,0,9,5,0,8,2,0,4,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e4c8314418834518828c2),(527,p 0x3262d464b4a04a4e44831439882c518828c2),(2105,p 0x5ad6)] ?_
  decide +kernel

theorem step60660 : Forces 13 101 10 [1,6,0,0,5,9,8,2,0,4,0,3] [] Required := by
  refine priced 9998 [(270,p 0x19316a326250292712931134618830c2),(1081,p 0xc98b515292812938d24318818c2),(811,p 0x64c5a8992940b1c318818c2),(270,p 0xb5ac2108)] ?_
  decide +kernel

theorem step60661 : Forces 13 101 10 [1,6,0,0,5,0,8,2,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180819 : Forces 13 101 12 [1,6,0,0,5,0,8,2,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step408415 : Forces 13 101 15 [1,6,11,0,5,0,8,2,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408416 : Forces 13 101 15 [1,6,11,14,5,0,8,2,0,4,9,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143188)] ?_
  decide +kernel

theorem step434018 : Forces 13 101 16 [1,6,11,0,5,14,8,2,0,4,9,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step451014 : Forces 13 101 22 [1,6,11,15,5,14,8,2,0,4,9,3] [21] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step451015 : Forces 13 101 22 [1,6,11,15,5,14,8,2,21,4,9,3] [] Required := by
  refine collision 1 5 8 12 37 ?_
  decide +kernel

theorem step450994 : Forces 13 101 21 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step451014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450894 : Forces 13 101 20 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine advance 3 5 ?_ step450994
  decide +kernel

theorem step450529 : Forces 13 101 19 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step450894
  decide +kernel

theorem step449390 : Forces 13 101 18 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine advance 0 3 ?_ step450529
  decide +kernel

theorem step445128 : Forces 13 101 17 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine advance 1 3 ?_ step449390
  decide +kernel

theorem step434019 : Forces 13 101 16 [1,6,11,15,5,14,8,2,0,4,9,3] [] Required := by
  refine advance 9 12 ?_ step445128
  decide +kernel

theorem step434020 : Forces 13 101 16 [1,6,11,0,5,14,8,2,15,4,9,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step408417 : Forces 13 101 15 [1,6,11,0,5,14,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step434018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408418 : Forces 13 101 15 [1,6,11,0,5,0,8,2,14,4,9,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358111 : Forces 13 101 14 [1,6,11,0,5,0,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step408415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408416⟩, True.intro⟩, step408417⟩, True.intro⟩, True.intro⟩, step408418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268661 : Forces 13 101 13 [1,6,11,0,5,0,8,2,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step358111
  decide +kernel

theorem step180820 : Forces 13 101 12 [1,6,11,0,5,0,8,2,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step268661
  decide +kernel

theorem step180821 : Forces 13 101 12 [1,6,0,11,5,0,8,2,0,4,9,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step180822 : Forces 13 101 12 [1,6,0,0,5,11,8,2,0,4,9,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step180823 : Forces 13 101 12 [1,6,0,0,5,0,8,2,11,4,9,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113205 : Forces 13 101 11 [1,6,0,0,5,0,8,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step180819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180820⟩, step180821⟩, True.intro⟩, step180822⟩, True.intro⟩, True.intro⟩, step180823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60662 : Forces 13 101 10 [1,6,0,0,5,0,8,2,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step113205
  decide +kernel

theorem step28311 : Forces 13 101 9 [1,6,0,0,5,0,8,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60658⟩, step60659⟩, True.intro⟩, step60660⟩, True.intro⟩, True.intro⟩, step60661⟩, True.intro⟩, step60662⟩, True.intro⟩
  decide +kernel

theorem step28312 : Forces 13 101 9 [1,6,0,0,5,0,0,2,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60663 : Forces 13 101 10 [1,6,0,0,5,0,0,2,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step60664 : Forces 13 101 10 [1,6,9,0,5,0,0,2,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step60665 : Forces 13 101 10 [1,6,0,9,5,0,0,2,0,4,8,3] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step113206 : Forces 13 101 11 [1,6,0,0,5,9,0,2,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step113207 : Forces 13 101 11 [1,6,10,0,5,9,0,2,0,4,8,3] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0a90730839468c41852082902),(1667,p 0x12948839c2108)] ?_
  decide +kernel

theorem step113208 : Forces 13 101 11 [1,6,0,10,5,9,0,2,0,4,8,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113209 : Forces 13 101 11 [1,6,0,0,5,9,10,2,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113210 : Forces 13 101 11 [1,6,0,0,5,9,0,2,10,4,8,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60666 : Forces 13 101 10 [1,6,0,0,5,9,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step113206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113207⟩, step113208⟩, True.intro⟩, True.intro⟩, step113209⟩, True.intro⟩, step113210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60667 : Forces 13 101 10 [1,6,0,0,5,0,9,2,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60668 : Forces 13 101 10 [1,6,0,0,5,0,0,2,9,4,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step28313 : Forces 13 101 9 [1,6,0,0,5,0,0,2,0,4,8,3] [] Required := by
  refine splitGap ?_ step60663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60664⟩, step60665⟩, True.intro⟩, step60666⟩, step60667⟩, True.intro⟩, step60668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12964 : Forces 13 101 8 [1,6,0,0,5,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step28307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28308⟩, step28309⟩, True.intro⟩, step28310⟩, step28311⟩, True.intro⟩, step28312⟩, True.intro⟩, step28313⟩, True.intro⟩
  decide +kernel

theorem step5960 : Forces 13 101 7 [1,6,0,0,5,0,0,2,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12964
  decide +kernel

theorem step5961 : Forces 13 101 7 [1,0,6,0,5,0,0,2,0,4,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step5962 : Forces 13 101 7 [1,0,0,6,5,0,0,2,0,4,0,3] [] Required := by
  refine priced 28 [(1,p 0xc98b51931282a99062883106962882),(1,p 0xc98b51931282699062873105962882),(1,p 0xc98b5172d282689062873105962882)] ?_
  decide +kernel

theorem step12965 : Forces 13 101 8 [1,0,0,0,5,6,0,2,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step60669 : Forces 13 101 10 [1,7,0,0,5,6,0,2,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step60670 : Forces 13 101 10 [1,7,9,0,5,6,0,2,0,4,0,3] [] Required := by
  refine priced 68 [(4,p 0x3262d464c4a0a94730939488c41862083102),(1,p 0x3262d464c4a0a92730939468c41852082902),(1,p 0x3262d454a4a089073083942908)] ?_
  decide +kernel

theorem step60671 : Forces 13 101 10 [1,7,0,9,5,6,0,2,0,4,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step60672 : Forces 13 101 10 [1,7,0,0,5,6,9,2,0,4,0,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60673 : Forces 13 101 10 [1,7,0,0,5,6,0,2,9,4,0,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step113211 : Forces 13 101 11 [1,7,0,0,5,6,0,2,0,4,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408419 : Forces 13 101 15 [1,7,10,0,5,6,0,2,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408420 : Forces 13 101 15 [1,7,10,14,5,6,0,2,0,4,9,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c8)] ?_
  decide +kernel

theorem step408421 : Forces 13 101 15 [1,7,10,0,5,6,14,2,0,4,9,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step408422 : Forces 13 101 15 [1,7,10,0,5,6,0,2,14,4,9,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358112 : Forces 13 101 14 [1,7,10,0,5,6,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step408419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408420⟩, True.intro⟩, True.intro⟩, step408421⟩, True.intro⟩, step408422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268662 : Forces 13 101 13 [1,7,10,0,5,6,0,2,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step358112
  decide +kernel

theorem step180824 : Forces 13 101 12 [1,7,10,0,5,6,0,2,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step268662
  decide +kernel

theorem step113212 : Forces 13 101 11 [1,7,10,0,5,6,0,2,0,4,9,3] [] Required := by
  refine advance 4 6 ?_ step180824
  decide +kernel

theorem step113213 : Forces 13 101 11 [1,7,0,10,5,6,0,2,0,4,9,3] [] Required := by
  refine priced 9998 [(417,p 0x64c4a0b94730939441c834618830c2),(416,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step113214 : Forces 13 101 11 [1,7,0,0,5,6,10,2,0,4,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step113215 : Forces 13 101 11 [1,7,0,0,5,6,0,2,10,4,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60674 : Forces 13 101 10 [1,7,0,0,5,6,0,2,0,4,9,3] [] Required := by
  refine splitGap ?_ step113211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113212⟩, step113213⟩, True.intro⟩, True.intro⟩, step113214⟩, True.intro⟩, step113215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28314 : Forces 13 101 9 [1,7,0,0,5,6,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step60669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60670⟩, step60671⟩, True.intro⟩, True.intro⟩, step60672⟩, True.intro⟩, step60673⟩, True.intro⟩, step60674⟩, True.intro⟩
  decide +kernel

theorem step12966 : Forces 13 101 8 [1,7,0,0,5,6,0,2,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step28314
  decide +kernel

theorem step12967 : Forces 13 101 8 [1,0,7,0,5,6,0,2,0,4,0,3] [] Required := by
  refine priced 10001 [(862,p 0x64c5a8c98941520e610728d1883162882),(345,p 0x64c5a8a94941120e610728b10830e1882),(345,p 0x19316a2239cc10840e1882),(86,p 0x192d6a0a1082),(86,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12968 : Forces 13 101 8 [1,0,0,7,5,6,0,2,0,4,0,3] [] Required := by
  refine priced 9998 [(833,p 0x64c5a8c98941528e610728839069a3082),(834,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step12969 : Forces 13 101 8 [1,0,0,0,5,6,7,2,0,4,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8c98940b49c5a4c25252279a3082),(128,p 0x3262d464c4a05a4e2d262269a3082),(45,p 0x3262d464c4a0524e29261e69a3082),(21,p 0xc98b51931281e6922082),(157,p 0xc98b51931281a4922082),(160,p 0xc98b51929281a4922082),(602,p 0xc98b51729281a4922082),(21,p 0xc98b51729281a48e1882),(157,p 0xc98b51729281a38e1882),(20,p 0xc98b51725281a38e1882),(140,p 0x3262d42d291a38e1882),(206,p 0x3262d425291238e1882)] ?_
  decide +kernel

theorem step12970 : Forces 13 101 8 [1,0,0,0,5,6,0,2,7,4,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step12971 : Forces 13 101 8 [1,0,0,0,5,6,0,2,0,4,7,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step5963 : Forces 13 101 7 [1,0,0,0,5,6,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step12965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12966⟩, step12967⟩, step12968⟩, True.intro⟩, True.intro⟩, step12969⟩, True.intro⟩, step12970⟩, True.intro⟩, step12971⟩, True.intro⟩
  decide +kernel

theorem step5964 : Forces 13 101 7 [1,0,0,0,5,0,6,2,0,4,0,3] [] Required := by
  refine priced 10004 [(91,p 0xc98b519312818939528c5227962882),(548,p 0xc98b519312818939320c5227962882),(92,p 0xc98b519312818939320c5225962882),(228,p 0x19316a1294911cc51648e1882),(548,p 0xc5ac38a1082),(685,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step5965 : Forces 13 101 7 [1,0,0,0,5,0,0,2,6,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step5966 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,4,6,3] [] Required := by
  refine priced 10003 [(417,p 0x32625055120c51a6962882),(208,p 0x32625055120c51a5962882),(417,p 0x3262504d120c51a5922082),(1041,p 0x44d18c51238a1082),(209,p 0x18c60a1082)] ?_
  decide +kernel

theorem step2277 : Forces 13 101 6 [1,0,0,0,5,0,0,2,0,4,0,3] [] Required := by
  refine splitGap ?_ step5959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5960⟩, step5961⟩, step5962⟩, True.intro⟩, step5963⟩, step5964⟩, True.intro⟩, step5965⟩, True.intro⟩, step5966⟩, True.intro⟩
  decide +kernel

end Pure13L101
