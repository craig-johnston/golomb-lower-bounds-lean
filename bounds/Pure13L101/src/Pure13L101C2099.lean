import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9528 : Forces 13 101 7 [3,4,0,1,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step9529 : Forces 13 101 7 [3,4,6,1,0,0,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9530 : Forces 13 101 7 [3,4,0,1,6,0,5,0,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9531 : Forces 13 101 7 [3,4,0,1,0,6,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9532 : Forces 13 101 7 [3,4,0,1,0,0,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0xcb2c98940a49c9a2414834518828c2),(385,p 0xcb2a92940949c896294824418820c2),(384,p 0x64a528318c),(385,p 0x325294),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step9533 : Forces 13 101 7 [3,4,0,1,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb262925ca41c99e39482c518828c2),(588,p 0xcb262925c941c99e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9534 : Forces 13 101 7 [3,4,0,1,0,0,5,0,0,6,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step98445 : Forces 13 101 10 [3,4,0,1,0,0,5,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98446 : Forces 13 101 10 [3,4,9,1,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step98447 : Forces 13 101 10 [3,4,0,1,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(741,p 0x32caa4a0e44831439882c518828c2),(370,p 0x154c8420318c)] ?_
  decide +kernel

theorem step164439 : Forces 13 101 11 [3,4,0,1,0,9,5,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164440 : Forces 13 101 11 [3,4,10,1,0,9,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step164441 : Forces 13 101 11 [3,4,0,1,10,9,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251514 : Forces 13 101 12 [3,4,0,1,0,9,5,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251515 : Forces 13 101 12 [3,4,11,1,0,9,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step251516 : Forces 13 101 12 [3,4,0,1,11,9,5,10,0,0,6,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251517 : Forces 13 101 12 [3,4,0,1,0,9,5,10,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step347984 : Forces 13 101 13 [3,4,0,1,0,9,5,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347985 : Forces 13 101 13 [3,4,12,1,0,9,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step347986 : Forces 13 101 13 [3,4,0,1,12,9,5,10,0,11,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c4a4c34618828c2),(1,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step347987 : Forces 13 101 13 [3,4,0,1,0,9,5,10,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step251518 : Forces 13 101 12 [3,4,0,1,0,9,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step347984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347985⟩, True.intro⟩, step347986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164442 : Forces 13 101 11 [3,4,0,1,0,9,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step251514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251515⟩, True.intro⟩, step251516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251517⟩, step251518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164443 : Forces 13 101 11 [3,4,0,1,0,9,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step164444 : Forces 13 101 11 [3,4,0,1,0,9,5,0,0,10,6,2] [] Required := by
  refine priced 13 [(1,p 0xcaa4a0e21061e39482c418820c2),(1,p 0xca64a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step98448 : Forces 13 101 10 [3,4,0,1,0,9,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step164439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164440⟩, True.intro⟩, step164441⟩, True.intro⟩, True.intro⟩, step164442⟩, step164443⟩, step164444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164445 : Forces 13 101 11 [3,4,0,1,0,0,5,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164446 : Forces 13 101 11 [3,4,10,1,0,0,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step164447 : Forces 13 101 11 [3,4,0,1,10,0,5,9,0,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step251519 : Forces 13 101 12 [3,4,0,1,0,10,5,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251520 : Forces 13 101 12 [3,4,11,1,0,10,5,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step251521 : Forces 13 101 12 [3,4,0,1,11,10,5,9,0,0,6,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251522 : Forces 13 101 12 [3,4,0,1,0,10,5,9,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step347988 : Forces 13 101 13 [3,4,0,1,0,10,5,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347989 : Forces 13 101 13 [3,4,12,1,0,10,5,9,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step347990 : Forces 13 101 13 [3,4,0,1,12,10,5,9,0,11,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c4a4c34618828c2),(1,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step347991 : Forces 13 101 13 [3,4,0,1,0,10,5,9,12,11,6,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step251523 : Forces 13 101 12 [3,4,0,1,0,10,5,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step347988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347989⟩, True.intro⟩, step347990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164448 : Forces 13 101 11 [3,4,0,1,0,10,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step251519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251520⟩, True.intro⟩, step251521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251522⟩, step251523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251524 : Forces 13 101 12 [3,4,0,1,0,0,5,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step251525 : Forces 13 101 12 [3,4,11,1,0,0,5,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step251526 : Forces 13 101 12 [3,4,0,1,11,0,5,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251527 : Forces 13 101 12 [3,4,0,1,0,11,5,9,10,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step251528 : Forces 13 101 12 [3,4,0,1,0,0,5,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164449 : Forces 13 101 11 [3,4,0,1,0,0,5,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step251524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251525⟩, True.intro⟩, step251526⟩, step251527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251529 : Forces 13 101 12 [3,4,0,1,0,0,5,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251530 : Forces 13 101 12 [3,4,11,1,0,0,5,9,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step251531 : Forces 13 101 12 [3,4,0,1,11,0,5,9,0,10,6,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step251532 : Forces 13 101 12 [3,4,0,1,0,11,5,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251533 : Forces 13 101 12 [3,4,0,1,0,0,5,9,11,10,6,2] [] Required := by
  refine priced 9999 [(370,p 0x9a641482c518828c2),(247,p 0x9a239482c518828c2),(741,p 0x89e294824418820c2)] ?_
  decide +kernel

theorem step164450 : Forces 13 101 11 [3,4,0,1,0,0,5,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step251529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251530⟩, True.intro⟩, step251531⟩, step251532⟩, True.intro⟩, True.intro⟩, step251533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98449 : Forces 13 101 10 [3,4,0,1,0,0,5,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step164445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164446⟩, True.intro⟩, step164447⟩, step164448⟩, True.intro⟩, True.intro⟩, step164449⟩, step164450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98450 : Forces 13 101 10 [3,4,0,1,0,0,5,0,9,0,6,2] [] Required := by
  refine priced 10001 [(417,p 0x32629264a41c99e39482c518828c2),(208,p 0x32629254941c99e39482c518828c2),(625,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step164451 : Forces 13 101 11 [3,4,0,1,0,0,5,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164452 : Forces 13 101 11 [3,4,10,1,0,0,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164453 : Forces 13 101 11 [3,4,0,1,10,0,5,0,0,9,6,2] [] Required := by
  refine priced 25 [(1,p 0xcb2520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step164454 : Forces 13 101 11 [3,4,0,1,0,10,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step164455 : Forces 13 101 11 [3,4,0,1,0,0,5,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164456 : Forces 13 101 11 [3,4,0,1,0,0,5,0,10,9,6,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98451 : Forces 13 101 10 [3,4,0,1,0,0,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step164451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164452⟩, True.intro⟩, step164453⟩, step164454⟩, True.intro⟩, step164455⟩, step164456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48136 : Forces 13 101 9 [3,4,0,1,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step98445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98446⟩, True.intro⟩, step98447⟩, step98448⟩, True.intro⟩, step98449⟩, step98450⟩, step98451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21037 : Forces 13 101 8 [3,4,0,1,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48136
  decide +kernel

theorem step9535 : Forces 13 101 7 [3,4,0,1,0,0,5,0,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21037
  decide +kernel

theorem step3686 : Forces 13 101 6 [3,4,0,1,0,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9529⟩, True.intro⟩, step9530⟩, step9531⟩, True.intro⟩, step9532⟩, step9533⟩, step9534⟩, step9535⟩, True.intro⟩
  decide +kernel

theorem step9536 : Forces 13 101 7 [3,4,0,1,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step9537 : Forces 13 101 7 [3,4,6,1,0,0,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9538 : Forces 13 101 7 [3,4,0,1,6,0,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9539 : Forces 13 101 7 [3,4,0,1,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step9540 : Forces 13 101 7 [3,4,0,1,0,0,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0xcb2c98940a49c9a2414834518828c2),(385,p 0xcb2a92940949c896294824418820c2),(384,p 0x64a528318c),(385,p 0x325294),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step9541 : Forces 13 101 7 [3,4,0,1,0,0,0,5,6,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832aa6494834618830c2),(60,p 0xcb2629231482a9a6394834618830c2),(758,p 0xcb2629231482a9a231482c518828c2),(90,p 0x65729492689a294824418820c2),(163,p 0xc5ac79a294a1c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9542 : Forces 13 101 7 [3,4,0,1,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a9a2414834518828c2),(1,p 0xc98b51729282289a314824418820c2),(1,p 0xc5ac39ce),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step98452 : Forces 13 101 10 [3,4,0,1,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step98453 : Forces 13 101 10 [3,4,9,1,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step98454 : Forces 13 101 10 [3,4,0,1,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941344831439882c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step164457 : Forces 13 101 11 [3,4,0,1,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164458 : Forces 13 101 11 [3,4,10,1,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164459 : Forces 13 101 11 [3,4,0,1,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251534 : Forces 13 101 12 [3,4,0,1,0,9,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251535 : Forces 13 101 12 [3,4,11,1,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step251536 : Forces 13 101 12 [3,4,0,1,11,9,10,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251537 : Forces 13 101 12 [3,4,0,1,0,9,10,5,11,0,6,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251538 : Forces 13 101 12 [3,4,0,1,0,9,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step164460 : Forces 13 101 11 [3,4,0,1,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step251534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251535⟩, True.intro⟩, step251536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251537⟩, step251538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164461 : Forces 13 101 11 [3,4,0,1,0,9,0,5,10,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x19314918a41724e622414834518828c2),(233,p 0x19314918a41324e61e394834518828c2),(232,p 0x19314916a41324e61a31482c418820c2),(233,p 0xc94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step251539 : Forces 13 101 12 [3,4,0,1,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251540 : Forces 13 101 12 [3,4,11,1,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step251541 : Forces 13 101 12 [3,4,0,1,11,9,0,5,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step251542 : Forces 13 101 12 [3,4,0,1,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step251543 : Forces 13 101 12 [3,4,0,1,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step164462 : Forces 13 101 11 [3,4,0,1,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step251539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251540⟩, True.intro⟩, step251541⟩, True.intro⟩, step251542⟩, True.intro⟩, step251543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98455 : Forces 13 101 10 [3,4,0,1,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164458⟩, True.intro⟩, step164459⟩, True.intro⟩, step164460⟩, True.intro⟩, step164461⟩, step164462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164463 : Forces 13 101 11 [3,4,0,1,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164464 : Forces 13 101 11 [3,4,10,1,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step164465 : Forces 13 101 11 [3,4,0,1,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 10001 [(536,p 0x1964c4a05a4e4c8314418834618828c2),(357,p 0x1964c4a04a4e44831439882c518828c2),(178,p 0x653252822318a24418818c2)] ?_
  decide +kernel

theorem step251544 : Forces 13 101 12 [3,4,0,1,0,10,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251545 : Forces 13 101 12 [3,4,11,1,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step251546 : Forces 13 101 12 [3,4,0,1,11,10,9,5,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step251547 : Forces 13 101 12 [3,4,0,1,0,10,9,5,11,0,6,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251548 : Forces 13 101 12 [3,4,0,1,0,10,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step164466 : Forces 13 101 11 [3,4,0,1,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step251544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251545⟩, True.intro⟩, step251546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251547⟩, step251548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164467 : Forces 13 101 11 [3,4,0,1,0,0,9,5,10,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x19314918a40a51c9a2414834518828c2),(333,p 0xc98a48b52099a31482c418820c2),(167,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step251549 : Forces 13 101 12 [3,4,0,1,0,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251550 : Forces 13 101 12 [3,4,11,1,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step251551 : Forces 13 101 12 [3,4,0,1,11,0,9,5,0,10,6,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44731439882c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step347992 : Forces 13 101 13 [3,4,0,1,0,11,9,5,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347993 : Forces 13 101 13 [3,4,12,1,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step347994 : Forces 13 101 13 [3,4,0,1,12,11,9,5,0,10,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c4a4c34618828c2),(1,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step347995 : Forces 13 101 13 [3,4,0,1,0,11,9,5,12,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251552 : Forces 13 101 12 [3,4,0,1,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step347992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347993⟩, True.intro⟩, step347994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251553 : Forces 13 101 12 [3,4,0,1,0,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step164468 : Forces 13 101 11 [3,4,0,1,0,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step251549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251550⟩, True.intro⟩, step251551⟩, step251552⟩, True.intro⟩, True.intro⟩, step251553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98456 : Forces 13 101 10 [3,4,0,1,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164464⟩, True.intro⟩, step164465⟩, step164466⟩, True.intro⟩, True.intro⟩, step164467⟩, step164468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98457 : Forces 13 101 10 [3,4,0,1,0,0,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699e39482c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164469 : Forces 13 101 11 [3,4,0,1,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164470 : Forces 13 101 11 [3,4,10,1,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164471 : Forces 13 101 11 [3,4,0,1,10,0,0,5,0,9,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step251554 : Forces 13 101 12 [3,4,0,1,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251555 : Forces 13 101 12 [3,4,11,1,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step251556 : Forces 13 101 12 [3,4,0,1,11,10,0,5,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step347996 : Forces 13 101 13 [3,4,0,1,0,10,11,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347997 : Forces 13 101 13 [3,4,12,1,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step347998 : Forces 13 101 13 [3,4,0,1,12,10,11,5,0,9,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step347999 : Forces 13 101 13 [3,4,0,1,0,10,11,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step251557 : Forces 13 101 12 [3,4,0,1,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step347996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347997⟩, True.intro⟩, step347998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251558 : Forces 13 101 12 [3,4,0,1,0,10,0,5,11,9,6,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164472 : Forces 13 101 11 [3,4,0,1,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step251554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251555⟩, True.intro⟩, step251556⟩, True.intro⟩, step251557⟩, True.intro⟩, step251558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164473 : Forces 13 101 11 [3,4,0,1,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164474 : Forces 13 101 11 [3,4,0,1,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step98458 : Forces 13 101 10 [3,4,0,1,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164470⟩, True.intro⟩, step164471⟩, step164472⟩, step164473⟩, True.intro⟩, step164474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48137 : Forces 13 101 9 [3,4,0,1,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step98452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98453⟩, True.intro⟩, step98454⟩, step98455⟩, step98456⟩, True.intro⟩, step98457⟩, step98458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21038 : Forces 13 101 8 [3,4,0,1,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48137
  decide +kernel

theorem step9543 : Forces 13 101 7 [3,4,0,1,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21038
  decide +kernel

theorem step3687 : Forces 13 101 6 [3,4,0,1,0,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step9536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9537⟩, True.intro⟩, step9538⟩, step9539⟩, step9540⟩, True.intro⟩, step9541⟩, step9542⟩, step9543⟩, True.intro⟩
  decide +kernel

theorem step3688 : Forces 13 101 6 [3,4,0,1,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(196,p 0x1964c524caa99e394834518828c2),(392,p 0x1964c524ca699e394834518828c2),(196,p 0x1964c524ca699e39482c418820c2),(392,p 0x1964c524aa699e39482c418820c2),(393,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step9544 : Forces 13 101 7 [3,4,0,1,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step9545 : Forces 13 101 7 [3,4,6,1,0,0,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9546 : Forces 13 101 7 [3,4,0,1,6,0,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9547 : Forces 13 101 7 [3,4,0,1,0,6,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(117,p 0xc98b51965728e622414834618830c2),(526,p 0xc98b51955320e61e39482c418820c2),(117,p 0xc98b51955320e61e394824418820c2),(527,p 0xc98b51955120e61e394824418820c2),(58,p 0xc98b51755120e61e394824418820c2),(59,p 0xc98b51755120e61a314824418820c2),(58,p 0xc98b5174d120e61a314824418820c2),(1053,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9548 : Forces 13 101 7 [3,4,0,1,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9549 : Forces 13 101 7 [3,4,0,1,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a9a2414834518828c2),(1,p 0xc98b51729282289a314824418820c2),(1,p 0xc5ac39ce),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step9550 : Forces 13 101 7 [3,4,0,1,0,0,0,0,6,5,0,2] [] Required := by
  refine priced 9997 [(588,p 0xc98b50c5a4baa99e39482c518828c2),(588,p 0xc98b50c5a4ba699e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9551 : Forces 13 101 7 [3,4,0,1,0,0,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x32aa289a314824418820c2),(1666,p 0x89e6962948),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step3689 : Forces 13 101 6 [3,4,0,1,0,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step9544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9545⟩, True.intro⟩, step9546⟩, step9547⟩, step9548⟩, step9549⟩, step9550⟩, True.intro⟩, step9551⟩, True.intro⟩
  decide +kernel

theorem step3690 : Forces 13 101 6 [3,4,0,1,0,0,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step1214 : Forces 13 101 5 [3,0,4,1,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(179,p 0x32cb2caa9a241481ca3162882),(90,p 0x32cb2aa689e39481ca3162882),(18,p 0x32cb2aa689e314818a3122082),(788,p 0x32cb2aa689a314818a3122082),(90,p 0x32cb29a689a314818a3122082),(18,p 0x32caa9a689a314818a3122082),(376,p 0x32ca69a6896294814a3122082),(18,p 0x32ca68a2896294814a3122082),(143,p 0x19294a1e318c),(215,p 0x316b1e318c),(144,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1215 : Forces 13 101 5 [3,0,0,1,4,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(329,p 0x32cb2caa89062883106962882),(66,p 0x32cb2ca689062883105962882),(263,p 0x32cb2ca689062873105962882),(66,p 0x32cb2aa689062873105962882),(197,p 0x32cb2aa688e62873105962882),(197,p 0x32cb29a688e62873105922082),(724,p 0x1955344f18c60a1082)] ?_
  decide +kernel

end Pure13L101
