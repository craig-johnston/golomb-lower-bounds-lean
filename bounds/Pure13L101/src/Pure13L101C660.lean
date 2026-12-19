import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30653 : Forces 13 101 9 [1,0,0,4,0,0,0,7,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step119433 : Forces 13 101 11 [1,8,0,4,0,0,0,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step119434 : Forces 13 101 11 [1,8,10,4,0,0,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314918a4134cf1ca40c51852882942),(666,p 0x3262924d13462902946),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step119435 : Forces 13 101 11 [1,8,0,4,10,0,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step190006 : Forces 13 101 12 [1,8,0,4,0,10,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step190007 : Forces 13 101 12 [1,8,11,4,0,10,0,7,6,0,2,3] [] Required := by
  refine priced 10001 [(857,p 0xc98a48c520992730f1ca40c51852882942),(286,p 0x3262922d482649cc3462902946)] ?_
  decide +kernel

theorem step190008 : Forces 13 101 12 [1,8,0,4,11,10,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step277765 : Forces 13 101 13 [1,8,0,4,0,10,11,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277766 : Forces 13 101 13 [1,8,12,4,0,10,11,7,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277767 : Forces 13 101 13 [1,8,0,4,12,10,11,7,6,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step277768 : Forces 13 101 13 [1,8,0,4,0,10,11,7,6,12,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step190009 : Forces 13 101 12 [1,8,0,4,0,10,11,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step277765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277766⟩, True.intro⟩, step277767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190010 : Forces 13 101 12 [1,8,0,4,0,10,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119436 : Forces 13 101 11 [1,8,0,4,0,10,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step190006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190007⟩, True.intro⟩, step190008⟩, True.intro⟩, step190009⟩, True.intro⟩, True.intro⟩, step190010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190011 : Forces 13 101 12 [1,8,0,4,0,0,10,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step190012 : Forces 13 101 12 [1,8,11,4,0,0,10,7,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step190013 : Forces 13 101 12 [1,8,0,4,11,0,10,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step277769 : Forces 13 101 13 [1,8,0,4,0,11,10,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277770 : Forces 13 101 13 [1,8,12,4,0,11,10,7,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step277771 : Forces 13 101 13 [1,8,0,4,12,11,10,7,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step277772 : Forces 13 101 13 [1,8,0,4,0,11,10,7,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190014 : Forces 13 101 12 [1,8,0,4,0,11,10,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step277769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277770⟩, True.intro⟩, step277771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190015 : Forces 13 101 12 [1,8,0,4,0,0,10,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119437 : Forces 13 101 11 [1,8,0,4,0,0,10,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step190011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190012⟩, True.intro⟩, step190013⟩, step190014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119438 : Forces 13 101 11 [1,8,0,4,0,0,0,7,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step64896 : Forces 13 101 10 [1,8,0,4,0,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step119433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119434⟩, True.intro⟩, step119435⟩, step119436⟩, step119437⟩, True.intro⟩, True.intro⟩, step119438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30654 : Forces 13 101 9 [1,8,0,4,0,0,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64896
  decide +kernel

theorem step30655 : Forces 13 101 9 [1,0,8,4,0,0,0,7,6,0,2,3] [] Required := by
  refine priced 9998 [(806,p 0x32629231482699e394818a3162882),(323,p 0x32629229482699a314814a3122082),(161,p 0x18a51344b14a4122082),(323,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step30656 : Forces 13 101 9 [1,0,0,4,8,0,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step64897 : Forces 13 101 10 [1,0,0,4,0,8,0,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step190016 : Forces 13 101 12 [1,9,0,4,0,8,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step190017 : Forces 13 101 12 [1,9,11,4,0,8,0,7,6,0,2,3] [] Required := by
  refine priced 10001 [(857,p 0xc98a48c520992730f1ca40c51852882942),(286,p 0x3262922d482649cc3462902946)] ?_
  decide +kernel

theorem step190018 : Forces 13 101 12 [1,9,0,4,11,8,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step277773 : Forces 13 101 13 [1,9,0,4,0,8,11,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277774 : Forces 13 101 13 [1,9,12,4,0,8,11,7,6,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step277775 : Forces 13 101 13 [1,9,0,4,12,8,11,7,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step277776 : Forces 13 101 13 [1,9,0,4,0,8,11,7,6,12,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step190019 : Forces 13 101 12 [1,9,0,4,0,8,11,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step277773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277774⟩, True.intro⟩, step277775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190020 : Forces 13 101 12 [1,9,0,4,0,8,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119439 : Forces 13 101 11 [1,9,0,4,0,8,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step190016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190017⟩, True.intro⟩, step190018⟩, True.intro⟩, step190019⟩, True.intro⟩, True.intro⟩, step190020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64898 : Forces 13 101 10 [1,9,0,4,0,8,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119439
  decide +kernel

theorem step64899 : Forces 13 101 10 [1,0,9,4,0,8,0,7,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64900 : Forces 13 101 10 [1,0,0,4,9,8,0,7,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step64901 : Forces 13 101 10 [1,0,0,4,0,8,9,7,6,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64902 : Forces 13 101 10 [1,0,0,4,0,8,0,7,6,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30657 : Forces 13 101 9 [1,0,0,4,0,8,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step64897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64898⟩, step64899⟩, True.intro⟩, step64900⟩, True.intro⟩, step64901⟩, True.intro⟩, True.intro⟩, step64902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64903 : Forces 13 101 10 [1,0,0,4,0,0,8,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step190021 : Forces 13 101 12 [1,9,0,4,0,0,8,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step190022 : Forces 13 101 12 [1,9,11,4,0,0,8,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step190023 : Forces 13 101 12 [1,9,0,4,11,0,8,7,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277777 : Forces 13 101 13 [1,9,0,4,0,11,8,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277778 : Forces 13 101 13 [1,9,12,4,0,11,8,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step277779 : Forces 13 101 13 [1,9,0,4,12,11,8,7,6,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step277780 : Forces 13 101 13 [1,9,0,4,0,11,8,7,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step190024 : Forces 13 101 12 [1,9,0,4,0,11,8,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step277777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277778⟩, True.intro⟩, step277779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190025 : Forces 13 101 12 [1,9,0,4,0,0,8,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119440 : Forces 13 101 11 [1,9,0,4,0,0,8,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step190021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190022⟩, True.intro⟩, step190023⟩, step190024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64904 : Forces 13 101 10 [1,9,0,4,0,0,8,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119440
  decide +kernel

theorem step64905 : Forces 13 101 10 [1,0,9,4,0,0,8,7,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64906 : Forces 13 101 10 [1,0,0,4,9,0,8,7,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step64907 : Forces 13 101 10 [1,0,0,4,0,9,8,7,6,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64908 : Forces 13 101 10 [1,0,0,4,0,0,8,7,6,9,2,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step30658 : Forces 13 101 9 [1,0,0,4,0,0,8,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step64903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64904⟩, step64905⟩, True.intro⟩, step64906⟩, step64907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30659 : Forces 13 101 9 [1,0,0,4,0,0,0,7,6,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14036 : Forces 13 101 8 [1,0,0,4,0,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step30653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30654⟩, step30655⟩, True.intro⟩, step30656⟩, step30657⟩, step30658⟩, True.intro⟩, True.intro⟩, step30659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14037 : Forces 13 101 8 [1,0,0,4,0,0,0,0,6,7,2,3] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step14038 : Forces 13 101 8 [1,0,0,4,0,0,0,0,0,6,2,3] [7] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step14039 : Forces 13 101 8 [1,7,0,4,0,0,0,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 11 8 ?_
  decide +kernel

theorem step14040 : Forces 13 101 8 [1,0,7,4,0,0,0,0,0,6,2,3] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step14041 : Forces 13 101 8 [1,0,0,4,7,0,0,0,0,6,2,3] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step64909 : Forces 13 101 10 [1,0,0,4,0,7,0,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step64910 : Forces 13 101 10 [1,9,0,4,0,7,0,0,0,6,2,3] [] Required := by
  refine priced 9998 [(769,p 0x195d120e61e39482c418820c2),(769,p 0x194d120e61e314824418820c2),(770,p 0x1344739c294a),(769,p 0x2239ce)] ?_
  decide +kernel

theorem step64911 : Forces 13 101 10 [1,0,9,4,0,7,0,0,0,6,2,3] [] Required := by
  refine priced 100 [(2,p 0x1965320e61e394818a3162882),(5,p 0x1965320e61e394818a3122082),(2,p 0x195d120e61e394818a3122082),(1,p 0x194d11ce61a314818a3122082),(18,p 0x2689e39cc14a50a1082)] ?_
  decide +kernel

theorem step64912 : Forces 13 101 10 [1,0,0,4,9,7,0,0,0,6,2,3] [] Required := by
  refine priced 4 [(1,p 0x65144739848a1082),(1,p 0x44739c48a1082)] ?_
  decide +kernel

theorem step64913 : Forces 13 101 10 [1,0,0,4,0,7,9,0,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0x195c941c420c3c72905922082),(1,p 0x9a2420e2c529048a1082),(1,p 0x990840529438a1082)] ?_
  decide +kernel

theorem step64914 : Forces 13 101 10 [1,0,0,4,0,7,0,9,0,6,2,3] [] Required := by
  refine priced 10000 [(556,p 0x1931282641cc3c72906922082),(555,p 0x1931282641cc3c72905922082),(1667,p 0xe738529438a1082)] ?_
  decide +kernel

theorem step64915 : Forces 13 101 10 [1,0,0,4,0,7,0,0,9,6,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629048a1082)] ?_
  decide +kernel

theorem step30660 : Forces 13 101 9 [1,0,0,4,0,7,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step64909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64910⟩, step64911⟩, True.intro⟩, step64912⟩, True.intro⟩, step64913⟩, step64914⟩, step64915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14042 : Forces 13 101 8 [1,0,0,4,0,7,0,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30660
  decide +kernel

theorem step14043 : Forces 13 101 8 [1,0,0,4,0,0,7,0,0,6,2,3] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step14044 : Forces 13 101 8 [1,0,0,4,0,0,0,7,0,6,2,3] [] Required := by
  refine priced 10001 [(556,p 0x3262504d14472906922082),(555,p 0x3262504d13c62905922082),(556,p 0x1134529438a1082),(1111,p 0xf34529438a1082)] ?_
  decide +kernel

theorem step14045 : Forces 13 101 8 [1,0,0,4,0,0,0,0,7,6,2,3] [] Required := by
  refine priced 10000 [(714,p 0x194d13c72906922082),(1429,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step6722 : Forces 13 101 7 [1,0,0,4,0,0,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step14038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14039⟩, step14040⟩, True.intro⟩, step14041⟩, step14042⟩, step14043⟩, step14044⟩, step14045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6723 : Forces 13 101 7 [1,0,0,0,4,0,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step30661 : Forces 13 101 9 [1,6,0,0,4,0,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step64916 : Forces 13 101 10 [1,6,8,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step64917 : Forces 13 101 10 [1,6,8,9,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step119441 : Forces 13 101 11 [1,6,8,0,4,9,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step119442 : Forces 13 101 11 [1,6,8,10,4,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step190026 : Forces 13 101 12 [1,6,8,0,4,9,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step190027 : Forces 13 101 12 [1,6,8,11,4,9,10,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step277781 : Forces 13 101 13 [1,6,8,0,4,9,10,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step277782 : Forces 13 101 13 [1,6,8,12,4,9,10,11,0,0,2,3] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step277783 : Forces 13 101 13 [1,6,8,0,4,9,10,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step277784 : Forces 13 101 13 [1,6,8,0,4,9,10,11,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190028 : Forces 13 101 12 [1,6,8,0,4,9,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step277781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277783⟩, step277784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277785 : Forces 13 101 13 [1,6,8,0,4,9,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step277786 : Forces 13 101 13 [1,6,8,12,4,9,10,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step277787 : Forces 13 101 13 [1,6,8,0,4,9,10,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step277788 : Forces 13 101 13 [1,6,8,0,4,9,10,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190029 : Forces 13 101 12 [1,6,8,0,4,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277787⟩, True.intro⟩, step277788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190030 : Forces 13 101 12 [1,6,8,0,4,9,10,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119443 : Forces 13 101 11 [1,6,8,0,4,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190028⟩, step190029⟩, step190030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190031 : Forces 13 101 12 [1,6,8,0,4,9,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190032 : Forces 13 101 12 [1,6,8,11,4,9,0,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step277789 : Forces 13 101 13 [1,6,8,0,4,9,11,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step277790 : Forces 13 101 13 [1,6,8,12,4,9,11,10,0,0,2,3] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step445564 : Forces 13 101 17 [1,6,8,0,4,9,11,10,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445565 : Forces 13 101 17 [1,6,8,16,4,9,11,10,12,0,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step445566 : Forces 13 101 17 [1,6,8,0,4,9,11,10,12,16,2,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step435189 : Forces 13 101 16 [1,6,8,0,4,9,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step445564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410698 : Forces 13 101 15 [1,6,8,0,4,9,11,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435189
  decide +kernel

theorem step362244 : Forces 13 101 14 [1,6,8,0,4,9,11,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410698
  decide +kernel

theorem step277791 : Forces 13 101 13 [1,6,8,0,4,9,11,10,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362244
  decide +kernel

theorem step277792 : Forces 13 101 13 [1,6,8,0,4,9,11,10,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190033 : Forces 13 101 12 [1,6,8,0,4,9,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277791⟩, step277792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277793 : Forces 13 101 13 [1,6,8,0,4,9,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step277794 : Forces 13 101 13 [1,6,8,12,4,9,0,10,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step277795 : Forces 13 101 13 [1,6,8,0,4,9,12,10,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step277796 : Forces 13 101 13 [1,6,8,0,4,9,0,10,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190034 : Forces 13 101 12 [1,6,8,0,4,9,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277794⟩, True.intro⟩, True.intro⟩, step277795⟩, True.intro⟩, True.intro⟩, step277796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190035 : Forces 13 101 12 [1,6,8,0,4,9,0,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119444 : Forces 13 101 11 [1,6,8,0,4,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190032⟩, True.intro⟩, True.intro⟩, step190033⟩, True.intro⟩, step190034⟩, step190035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190036 : Forces 13 101 12 [1,6,8,0,4,9,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190037 : Forces 13 101 12 [1,6,8,11,4,9,0,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step277797 : Forces 13 101 13 [1,6,8,0,4,9,11,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step277798 : Forces 13 101 13 [1,6,8,12,4,9,11,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step445567 : Forces 13 101 17 [1,6,8,0,4,9,11,12,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445568 : Forces 13 101 17 [1,6,8,16,4,9,11,12,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step449513 : Forces 13 101 18 [1,6,8,0,4,9,11,12,10,16,2,3] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449514 : Forces 13 101 18 [1,6,8,17,4,9,11,12,10,16,2,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step445569 : Forces 13 101 17 [1,6,8,0,4,9,11,12,10,16,2,3] [] Required := by
  refine splitGap ?_ step449513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435190 : Forces 13 101 16 [1,6,8,0,4,9,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step445567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410699 : Forces 13 101 15 [1,6,8,0,4,9,11,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435190
  decide +kernel

theorem step362245 : Forces 13 101 14 [1,6,8,0,4,9,11,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410699
  decide +kernel

theorem step277799 : Forces 13 101 13 [1,6,8,0,4,9,11,12,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362245
  decide +kernel

theorem step277800 : Forces 13 101 13 [1,6,8,0,4,9,11,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190038 : Forces 13 101 12 [1,6,8,0,4,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277799⟩, True.intro⟩, step277800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277801 : Forces 13 101 13 [1,6,8,0,4,9,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step277802 : Forces 13 101 13 [1,6,8,12,4,9,0,11,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step277803 : Forces 13 101 13 [1,6,8,0,4,9,12,11,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step277804 : Forces 13 101 13 [1,6,8,0,4,9,0,11,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190039 : Forces 13 101 12 [1,6,8,0,4,9,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277802⟩, True.intro⟩, True.intro⟩, step277803⟩, True.intro⟩, True.intro⟩, step277804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190040 : Forces 13 101 12 [1,6,8,0,4,9,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119445 : Forces 13 101 11 [1,6,8,0,4,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190037⟩, True.intro⟩, True.intro⟩, step190038⟩, step190039⟩, True.intro⟩, step190040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119446 : Forces 13 101 11 [1,6,8,0,4,9,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64918 : Forces 13 101 10 [1,6,8,0,4,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119442⟩, True.intro⟩, True.intro⟩, step119443⟩, step119444⟩, step119445⟩, step119446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119447 : Forces 13 101 11 [1,6,8,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119448 : Forces 13 101 11 [1,6,8,10,4,0,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119449 : Forces 13 101 11 [1,6,8,0,4,10,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190041 : Forces 13 101 12 [1,6,8,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190042 : Forces 13 101 12 [1,6,8,11,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step190043 : Forces 13 101 12 [1,6,8,0,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277805 : Forces 13 101 13 [1,6,8,0,4,0,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277806 : Forces 13 101 13 [1,6,8,12,4,0,9,10,11,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step277807 : Forces 13 101 13 [1,6,8,0,4,12,9,10,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step277808 : Forces 13 101 13 [1,6,8,0,4,0,9,10,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190044 : Forces 13 101 12 [1,6,8,0,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277806⟩, True.intro⟩, step277807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190045 : Forces 13 101 12 [1,6,8,0,4,0,9,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step119450 : Forces 13 101 11 [1,6,8,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190042⟩, True.intro⟩, step190043⟩, True.intro⟩, True.intro⟩, step190044⟩, step190045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190046 : Forces 13 101 12 [1,6,8,0,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190047 : Forces 13 101 12 [1,6,8,11,4,0,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step190048 : Forces 13 101 12 [1,6,8,0,4,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277809 : Forces 13 101 13 [1,6,8,0,4,0,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277810 : Forces 13 101 13 [1,6,8,12,4,0,9,11,10,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step277811 : Forces 13 101 13 [1,6,8,0,4,12,9,11,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step277812 : Forces 13 101 13 [1,6,8,0,4,0,9,11,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190049 : Forces 13 101 12 [1,6,8,0,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277810⟩, True.intro⟩, step277811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190050 : Forces 13 101 12 [1,6,8,0,4,0,9,0,10,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step119451 : Forces 13 101 11 [1,6,8,0,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190047⟩, True.intro⟩, step190048⟩, True.intro⟩, step190049⟩, True.intro⟩, step190050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119452 : Forces 13 101 11 [1,6,8,0,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64919 : Forces 13 101 10 [1,6,8,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119448⟩, True.intro⟩, step119449⟩, True.intro⟩, step119450⟩, step119451⟩, step119452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119453 : Forces 13 101 11 [1,6,8,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119454 : Forces 13 101 11 [1,6,8,10,4,0,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119455 : Forces 13 101 11 [1,6,8,0,4,10,0,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190051 : Forces 13 101 12 [1,6,8,0,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190052 : Forces 13 101 12 [1,6,8,11,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step190053 : Forces 13 101 12 [1,6,8,0,4,11,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277813 : Forces 13 101 13 [1,6,8,0,4,0,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277814 : Forces 13 101 13 [1,6,8,12,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step362246 : Forces 13 101 14 [1,6,8,0,4,12,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362247 : Forces 13 101 14 [1,6,8,13,4,12,10,9,11,0,2,3] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step362248 : Forces 13 101 14 [1,6,8,0,4,12,10,9,11,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step277815 : Forces 13 101 13 [1,6,8,0,4,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277816 : Forces 13 101 13 [1,6,8,0,4,0,10,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190054 : Forces 13 101 12 [1,6,8,0,4,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step277813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277814⟩, True.intro⟩, step277815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190055 : Forces 13 101 12 [1,6,8,0,4,0,10,9,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step119456 : Forces 13 101 11 [1,6,8,0,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190052⟩, True.intro⟩, step190053⟩, True.intro⟩, True.intro⟩, step190054⟩, step190055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190056 : Forces 13 101 12 [1,6,8,0,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190057 : Forces 13 101 12 [1,6,8,11,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step190058 : Forces 13 101 12 [1,6,8,0,4,11,0,9,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277817 : Forces 13 101 13 [1,6,8,0,4,0,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277818 : Forces 13 101 13 [1,6,8,12,4,0,11,9,10,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step362249 : Forces 13 101 14 [1,6,8,0,4,12,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362250 : Forces 13 101 14 [1,6,8,13,4,12,11,9,10,0,2,3] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step362251 : Forces 13 101 14 [1,6,8,0,4,12,11,9,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step277819 : Forces 13 101 13 [1,6,8,0,4,12,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277820 : Forces 13 101 13 [1,6,8,0,4,0,11,9,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190059 : Forces 13 101 12 [1,6,8,0,4,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step277817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277818⟩, True.intro⟩, step277819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190060 : Forces 13 101 12 [1,6,8,0,4,0,0,9,10,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step119457 : Forces 13 101 11 [1,6,8,0,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190057⟩, True.intro⟩, step190058⟩, step190059⟩, True.intro⟩, True.intro⟩, step190060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119458 : Forces 13 101 11 [1,6,8,0,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64920 : Forces 13 101 10 [1,6,8,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119454⟩, True.intro⟩, step119455⟩, step119456⟩, True.intro⟩, step119457⟩, step119458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119459 : Forces 13 101 11 [1,6,8,0,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step119460 : Forces 13 101 11 [1,6,8,10,4,0,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119461 : Forces 13 101 11 [1,6,8,0,4,10,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190061 : Forces 13 101 12 [1,6,8,0,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190062 : Forces 13 101 12 [1,6,8,11,4,0,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step190063 : Forces 13 101 12 [1,6,8,0,4,11,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277821 : Forces 13 101 13 [1,6,8,0,4,0,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277822 : Forces 13 101 13 [1,6,8,12,4,0,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step362252 : Forces 13 101 14 [1,6,8,0,4,12,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362253 : Forces 13 101 14 [1,6,8,13,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step362254 : Forces 13 101 14 [1,6,8,0,4,12,10,11,9,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step277823 : Forces 13 101 13 [1,6,8,0,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277824 : Forces 13 101 13 [1,6,8,0,4,0,10,11,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190064 : Forces 13 101 12 [1,6,8,0,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step277821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277822⟩, True.intro⟩, step277823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190065 : Forces 13 101 12 [1,6,8,0,4,0,10,0,9,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step119462 : Forces 13 101 11 [1,6,8,0,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190062⟩, True.intro⟩, step190063⟩, True.intro⟩, step190064⟩, True.intro⟩, step190065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190066 : Forces 13 101 12 [1,6,8,0,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190067 : Forces 13 101 12 [1,6,8,11,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step190068 : Forces 13 101 12 [1,6,8,0,4,11,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step277825 : Forces 13 101 13 [1,6,8,0,4,0,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step277826 : Forces 13 101 13 [1,6,8,12,4,0,11,10,9,0,2,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step362255 : Forces 13 101 14 [1,6,8,0,4,12,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362256 : Forces 13 101 14 [1,6,8,13,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step362257 : Forces 13 101 14 [1,6,8,0,4,12,11,10,9,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step277827 : Forces 13 101 13 [1,6,8,0,4,12,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277828 : Forces 13 101 13 [1,6,8,0,4,0,11,10,9,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190069 : Forces 13 101 12 [1,6,8,0,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step277825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step277826⟩, True.intro⟩, step277827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190070 : Forces 13 101 12 [1,6,8,0,4,0,0,10,9,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step119463 : Forces 13 101 11 [1,6,8,0,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190067⟩, True.intro⟩, step190068⟩, step190069⟩, True.intro⟩, True.intro⟩, step190070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119464 : Forces 13 101 11 [1,6,8,0,4,0,0,0,9,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64921 : Forces 13 101 10 [1,6,8,0,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119460⟩, True.intro⟩, step119461⟩, step119462⟩, step119463⟩, True.intro⟩, step119464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64922 : Forces 13 101 10 [1,6,8,0,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step30662 : Forces 13 101 9 [1,6,8,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64917⟩, True.intro⟩, step64918⟩, step64919⟩, step64920⟩, step64921⟩, step64922⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
